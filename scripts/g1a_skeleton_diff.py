#!/usr/bin/env python3
# g1a_skeleton_diff.py — Project Newton M1 v6.3.2, gate G1A (skeleton-diff allowlist) + G1B (tripwire).
# DRAFT 2026-11-12 (Newton). UNTESTED: this script has NEVER been run (only `ast.parse` was applied to it, for syntax).
# Trusted code; needs Jon's review. Implements ACCEPTANCE v5 section 4 (six numbered helper regions, one immediately
# before each of the 6 proof holes, Turing 2026-11-13 03:05Z) with Jon's v6.2 re-pass fixes (M1_V6_2_REPASS.md
# efc85683 §7 items 1-2; R61 f04135d5 B1, B4, N2, N3, N4, N5, N8): D26 eval%/unsafe*, D27 `?` tactics,
# D31 one-line docstring smuggle, D32 dangling trailers, m1h<k>_ name whitelist, size caps, set_option value cap,
# skeleton-side Fi uniqueness (ERROR).
# Reads two files, writes nothing, imports only hashlib/re/sys, spawns nothing.
# Usage: g1a_skeleton_diff.py <pinned_skeleton M1Solution.lean> <expected_skeleton_sha256> <submitted M1Solution.lean>
# Exit: 0 = PASS (prints "G1A PASS"), 1 = REJECT (prints "G1A REJECT: <rule>: <detail>" or "G1B REJECT: ..."), 2 = ERROR.
# v6.3.1 (Jon M1_V6_3_REPASS.md 0f05aa7c §5 items 1-4, paper only):
#   D33/B6: `/-` and `-/` banned on header lines and on column-0 `--` lines (only H_DOC's own delimiters remain);
#           `--` lines also get KW_BODY and the `@[` check.
#   D34/B7: COMP_ALL + G1B `config oracle preprocessors discharger`; KW_ALL `do` (G1B: `do` as a component).
#   D35/B8: KW_ALL + G1B `stop` (= `repeat sorry`, Init/Tactics.lean:1224).
#   N-a:    is_trailer tests `@[` only on non-H_DECL lines (one-line `@[simp] theorem` may end a region);
#           `--` lines may sit between a docstring and its header; QMARK_IDENT = Jon's dotted-allowing regex,
#           tightened by one extra lookbehind (a digit before the identifier start does not exempt it).
# v6.3.2 (Jon M1_V6_3_1_REPASS.md 2cb372aa §6 items 1-4, paper only; UNTESTED, never run):
#   B10:  keyword/`open` boundary. A hit is exempt only if the char before it is ASCII [A-Za-z0-9_] (Jon's boundary) AND
#         the identifier run it continues starts with an ASCII letter/`_` in every dotted segment (Newton N-g: closes
#         digit glue `0def`, `1theorem`, `h.1def`, which Jon's boundary alone exempts). comp() gets the same run check.
#   B11:  QMARK_IDENT dot exemption only after [\w'!?)\]}] (Lean's ASCII cdot `.apply?` is no longer exempt).
#   N-d:  BAD_CHARS runs over every line of the hole BEFORE the blank-line skip; adds the Unicode spaces that Python's
#         str.strip() removes (U+1680, U+2000-U+200A, U+202F, U+205F, U+3000); G1B also applies BAD_CHARS.
#   N-e:  optional `dbg*` prefix ban (G1A and G1B), fail closed.
import hashlib, re, sys

N_REGIONS = 6
BODY_HOLE = b"\n  sorry\n"          # each of the six proof holes is exactly this line in the skeleton
# Numbered markers (unchanged from v6.2; the v6.3 skeleton is byte-identical to v6.2, f2e18098).
# Official skeleton lines:
#   -- ===== M1 HELPER REGION BEGIN k (v6.2 gate G1A hole hk: see ACCEPTANCE v4 section 4) =====
#   -- ===== M1 HELPER REGION END k =====
MARKER_LINE = re.compile(rb"^-- ===== M1 HELPER REGION (BEGIN|END)(?: (\d+))?(?: \(.*\))? =====\r?$", re.M)

# Size caps (Jon R61 B4 rule 5; R62 B4(c)).
MAX_REGION_BYTES = 64 * 1024        # per helper region
MAX_BODY_BYTES = 32 * 1024          # per body hole
MAX_TOTAL_BYTES = 256 * 1024        # all 12 holes together
MAX_LINE_CHARS = 300                # per line, in every hole
MAX_DECLS_PER_REGION = 50           # column-0 theorem/lemma headers per region
SETOPT_MIN, SETOPT_MAX = 1, 4000000 # set_option values (R61 N3: `maxHeartbeats 0` = unlimited is banned)

def help_begin_pref(n):
    return f"-- ===== M1 HELPER REGION BEGIN {n} (".encode()

def help_end_line(n):
    return f"-- ===== M1 HELPER REGION END {n} =====\n".encode()

def die(code, msg):
    print(msg); sys.exit(code)

def marker_lines(blob):
    """Return (kind, number-or-None, exact-line-bytes-with-newline, offset) for every marker-shaped line."""
    out = []
    for m in MARKER_LINE.finditer(blob):
        kind = m.group(1).decode()
        num = int(m.group(2)) if m.group(2) is not None else None
        end = m.end()
        if end < len(blob) and blob[end:end+1] == b"\n":
            line = blob[m.start():end+1]
        else:
            line = blob[m.start():end]
        out.append((kind, num, line, m.start()))
    return out

def split_skeleton(k):
    """Return fixed segments F0..F12, hole kinds, region tags and official marker line bytes, in file order.

    Cuts, in order: helper 1, body 1, helper 2, body 2, …, helper 6, body 6 (12 holes, 13 fixed segments).
    Each helper region is empty in the pinned skeleton (BEGIN line immediately followed by the END line).
    """
    cuts = []                                   # (start, end, kind, tag) of hole bytes in k
    pos = 0
    while True:
        i = k.find(BODY_HOLE, pos)
        if i < 0: break
        cuts.append((i + 1, i + len(BODY_HOLE), "body", None))
        pos = i + len(BODY_HOLE) - 1

    official = []
    for n in range(1, N_REGIONS + 1):
        bp, el = help_begin_pref(n), help_end_line(n)
        if k.count(bp) != 1 or k.count(el) != 1:
            die(2, f"G1A ERROR: helper markers for region {n} not unique in skeleton")
        hb = k.index(bp)
        if hb != 0 and k[hb-1:hb] != b"\n":
            die(2, f"G1A ERROR: helper BEGIN {n} is not a whole line")
        hb_end = k.index(b"\n", hb) + 1
        he = k.index(el)
        if he != 0 and k[he-1:he] != b"\n":
            die(2, f"G1A ERROR: helper END {n} is not a whole line")
        if he != hb_end:
            die(2, f"G1A ERROR: skeleton helper region {n} is not empty")
        cuts.append((hb_end, he, "helper", n))
        official.append(k[hb:hb_end])
        official.append(el)

    found = marker_lines(k)
    def norm(b):
        return b if b.endswith(b"\n") else b + b"\n"
    official_n = set(map(norm, official))
    extras = [t for t in found if norm(t[2]) not in official_n]
    if extras:
        die(2, f"G1A ERROR: unexpected helper marker in skeleton: {extras[0][2]!r}")
    if len(found) != 2 * N_REGIONS:
        die(2, f"G1A ERROR: skeleton has {len(found)} helper marker lines (need {2 * N_REGIONS})")

    cuts.sort()
    if [c[2] for c in cuts].count("body") != N_REGIONS:
        die(2, f"G1A ERROR: skeleton does not have exactly {N_REGIONS} body holes")
    if [c[2] for c in cuts].count("helper") != N_REGIONS:
        die(2, f"G1A ERROR: skeleton does not have exactly {N_REGIONS} helper regions")
    expected_kinds = []
    for n in range(1, N_REGIONS + 1):
        expected_kinds.extend(["helper", "body"])
    if [c[2] for c in cuts] != expected_kinds:
        die(2, "G1A ERROR: helper regions are not immediately before each body hole in order")
    helper_tags = [c[3] for c in cuts if c[2] == "helper"]
    if helper_tags != list(range(1, N_REGIONS + 1)):
        die(2, f"G1A ERROR: helper region numbers not 1..{N_REGIONS} in file order: {helper_tags}")

    fixed, kinds, tags, prev = [], [], [], 0
    for s, e, kind, tag in cuts:
        fixed.append(k[prev:s]); kinds.append(kind); tags.append(tag); prev = e
    fixed.append(k[prev:])
    # v6.3 (R61 B4 rule 2, R62 B4 "partly fixed"): explicit skeleton-side assert that every fixed segment occurs
    # exactly once in the skeleton. It holds by construction today; an assert failure is a broken pin = ERROR.
    for i, f in enumerate(fixed):
        if not f or k.count(f) != 1:
            die(2, f"G1A ERROR: skeleton fixed segment F{i} is empty or occurs {k.count(f)} times (must be 1)")
    return fixed, kinds, tags, official

# ---- token rules (applied in every hole: 6 bodies and 6 regions) ----------------------------------------
# v6.3.2 (Jon R631 B10, report §3; Newton N-g): Lean-identifier boundary for keyword and component bans.
# A word occurrence is EXEMPT (taken as part of a longer identifier) only if BOTH hold:
#  (1) the char right before it is in `left_ok`: ASCII [A-Za-z0-9_] for kw() (= Jon's lookbehind (?<![A-Za-z0-9_])),
#      ASCII [A-Za-z0-9] for comp() ('_' and '.' separate components, unchanged). So `' ! ? .` and any non-ASCII char
#      no longer exempt: `'a'def` is char literal `'a'` + `def` (LC Lean/Parser/Basic.lean:1032-1033, tokenFnAux), `[0]?def`
#      and `x⁻¹def` end a token before `def` (`¹` is Python \w but not Lean isIdRest, LC Init/Meta/Defs.lean:121-134);
#  (2) the maximal run of [A-Za-z0-9_'!?.] that ends right before it splits on `.` into segments that each start with an
#      ASCII letter or `_` (one empty LEADING segment is allowed: `.foo_def`), and the char before the run is not `\`.
#      (2) is Newton's addition (N-g): `0def`, `1theorem`, `0b1def`, `2e5def`, `h.1def` lex as a number/field-index literal
#      followed by the keyword (decimalNumberFn Basic.lean:831-845 stops at the first non-digit; mkNodeToken :691-702
#      checks nothing after it), but a digit is in Jon's [A-Za-z0-9_]; `\` catches escapes such as `'\t'_def`.
# Right side: kw() (?![A-Za-z0-9_'!?]) as Jon proposes; comp() (?![A-Za-z0-9]) unchanged. Occurrences are searched
# OVERLAPPING (zero-width lookahead), so an exempt match cannot hide a later one. Anything unsure counts as a hit (fail closed).
_ASCII_ALNUM = frozenset("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789")
_ID_RUN = _ASCII_ALNUM | frozenset("_'!?.")
_ID_SEG = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*\Z")
def _continues_identifier(s, i):
    """Rule (2): True iff the word starting at s[i] continues an identifier that begins before it."""
    j = i
    while j > 0 and s[j-1] in _ID_RUN: j -= 1
    run = s[j:i]
    if not run or (j > 0 and s[j-1] == "\\"): return False
    segs = run.split(".")
    if len(segs) > 1 and segs[0] == "": segs = segs[1:]
    return all(_ID_SEG.match(x) for x in segs)
class _Hit:
    def __init__(self, w): self.w = w
    def group(self, i=0): return self.w
class _WordRule:
    """search(text) -> _Hit (group(0) = the word) for the first NON-exempt occurrence, else None."""
    def __init__(self, words, left_ok, right):
        self.rx = re.compile(r"(?=(" + "|".join(map(re.escape, words)) + r")" + right + r")")
        self.left_ok = left_ok
    def search(self, s):
        for m in self.rx.finditer(s):
            i = m.start(1)
            if not (i > 0 and s[i-1] in self.left_ok and _continues_identifier(s, i)):
                return _Hit(m.group(1))
        return None
def kw(words): return _WordRule(words, _ASCII_ALNUM | frozenset("_"), r"(?![A-Za-z0-9_'!?])")
# Component boundary: '_' and '.' SEPARATE components, so `term_elab`, `by_elab`, `IO.FS`, `native_decide` all hit.
def comp(words): return _WordRule(words, _ASCII_ALNUM, r"(?![A-Za-z0-9])")

KW_ALL = kw("""def abbrev instance example axiom opaque structure class inductive mutual namespace section end
 universe variable attribute import noncomputable protected partial unsafe deriving initialize builtin_initialize
 macro macro_rules syntax notation infix infixl infixr prefix postfix declare_syntax_cat elab elab_rules
 run_cmd run_tac run_elab run_meta by_elab simproc dsimproc export omit include sorry admit native_decide
 csimp extern implemented_by scoped
 hint says irreducible_def alias add_decl_doc register_simp_attr
 do stop""".split())
# v6.3 additions to KW_ALL (last line): R61 N2 `hint`/`says`; R61 N1 extra-declaration commands (D29 pre-build belt).
# v6.3.1 additions to KW_ALL (last line): `do` (Jon R63 B7/D34: no meta do-blocks in config/oracle terms) and
# `stop` (R63 B8/D35: `stop` = `repeat sorry`, Lean Init/Tactics.lean:1224).
KW_BODY = kw("theorem lemma private".split())          # allowed only as helper-region column-0 headers
COMP_ALL = comp("""elab Elab tactic Tactic init IO Kernel native Meta Environment evalExpr evalConst evalTerm
 setEnv modifyEnv addDecl addDeclCore addDeclWithoutChecking sorryAx ofReduceBool reduceBool trustCompiler
 skipKernelTC delab unexpander CoreM MetaM TacticM TermElabM CommandElabM
 Lean System FilePath ST Ref Task dbgTrace dbg_trace polyrith plausible slim_check with_weak_namespace unseal
 writeModule importModules idbg bv_decide bv_check by_elabq from_lrat lrat_proof
 config oracle preprocessors discharger""".split())
# v6.3 additions to COMP_ALL (last two lines): R61 B1 / R62 §7.1 components; R61 B4 with_weak_namespace, unseal;
# census (m1_v6_3/census/CENSUS.md): idbg (Lean/Elab/Idbg.lean evalConst + socket), bv_decide/bv_check
# (Lean/Meta/Tactic/BVDecide/External.lean IO.Process.spawn), by_elabq (Qq/Commands.lean:45 runs a meta do-block),
# from_lrat/lrat_proof (Mathlib.Tactic.Sat), writeModule/importModules (R61 B1, also covered by `Lean`).
# v6.3.1 addition (last line, Jon R63 B7/D34): tactic option terms that Lean/Mathlib compile and run at elaboration:
# Mathlib Linarith/Frontend.lean:511-516 derives Meta.evalExpr' (DeriveEvalExpr.lean:109, safety := .partial) for
# LinarithConfig, CertificateOracle, GlobalBranchingPreprocessor; `config` also covers `simp_config` (aesop) and every
# `(config := …)`. Config flags stay usable as `+flag` / `-flag`.
UNSAFE_ANY = re.compile(r"unsafe", re.I)               # R61 B1: any identifier CONTAINING unsafe (unsafeBaseIO, unsafeCast, ...)
PCT_TOKEN = re.compile(r"[\w'!?.]%")                   # R61 B1: a token ending in % (eval%, exact?%, linter_sets%); ` % ` with a space before is allowed
# v6.3.1 (Jon R63 N-a, report §3): bare `ident?` only. An identifier start that is preceded by a letter/underscore
# (part of a longer identifier) or by ' ! ? is exempt; a DIGIT before the start does not exempt (`2apply?` = numLit `2`
# then `apply?`, LC Lean/Parser/Basic.lean:831-845, 691-702; Jon R631 ruling (a) ACCEPT).
# v6.3.2 (Jon R631 B11, report §3/§6 item 2): a `.` before the start exempts ONLY when it is a projection / dotted-name
# dot, i.e. the char before the dot is in [\w'!?)\]}]. Lean's ASCII cdot (`cdotTk := unicode("· ", ". ")`,
# LC Init/NotationExtra.lean:320, cdot tactic :322) is not idFirst, so `  .apply?`, `first |.exact?`, `(.apply?)`
# lex as `.` + `apply?` and now REJECT, as in v6.3. `List.get?`, `l.get?`, `(…).get?` stay exempt.
# Bans apply? exact? rw? rw?? simp?! aesop? try? observe? bv_decide? etc.; `?_`, `?x`, `l[0]?` stay allowed.
QMARK_IDENT = re.compile(r"(?<![^\W\d])(?<!['!?])(?<![\w'!?)\]}]\.)[^\W\d][\w'!]*\?")
GUILLEMET = re.compile("[\u00ab\u00bb]")               # R61 N5 / R62 B4(b): no «» names in any hole
HASH_CMD = re.compile(r"#[A-Za-z]")                    # #eval #print #check #exit ... (allows #0, #[ ])
BAD_CHARS = re.compile("[\t\r\x00-\x08\x0b\x0c\x0e-\x1f\x7f\u0085\u00a0\u1680\u2000-\u200a\u200b-\u200d\u2028\u2029\u202f\u205f\u2060\u202a-\u202e\u2066-\u2069\u3000\ufeff]")
# v6.3: BAD_CHARS adds U+0085, U+00A0, U+2028, U+2029 (R61 N8).
# v6.3.2 (Jon R631 N-d): adds U+1680, U+2000-U+200A, U+202F, U+205F, U+3000. With these, every char that Python's
# str.isspace() accepts other than ' ' and '\n' is banned (\x1c-\x1f, \x0b, \x0c, \x85, \xa0, \u2028, \u2029 already were).
# Lean's `whitespace` (Basic.lean:563-585) skips only Char.isWhitespace = ' ' '\t' '\r' '\n' (LC Init/Data/Char/Basic.lean:97-98;
# '\t' and '\r' are errors there), so Lean reads none of these as whitespace. Applied to EVERY line of the hole.
# v6.3.2 (Jon R631 N-e, optional, fail closed): any identifier starting with `dbg` (dbgSleep, dbgTraceIfShared,
# dbgStackTrace, ...). Mathlib derives a `.partial` EvalExpr for all of LinarithConfig (Frontend.lean:512), so any value
# item is compiled and run. A digit before `dbg` does not exempt it.
DBG_PREFIX = re.compile(r"(?<![A-Za-z])dbg[A-Za-z0-9_'!?]*")
OPEN_KW = kw(["open"])                                 # v6.3.2 (B10): same boundary as every keyword
SETOPT_OK = re.compile(r"^\s*set_option (maxHeartbeats|maxRecDepth|synthInstance\.maxHeartbeats) ([0-9]+) in\s*$")
OPEN_OK = re.compile(r"^\s*open [A-Za-z0-9_.' ]+ in\s*$")
H_DECL = re.compile(r"^(@\[simp\] )?(private )?(theorem|lemma) \S")
H_SIMP = re.compile(r"^@\[simp\]$")
H_SETOPT = re.compile(r"^set_option (maxHeartbeats|maxRecDepth|synthInstance\.maxHeartbeats) ([0-9]+) in$")
H_DOC = re.compile(r"^/--(?:(?!-/).)*-/$")             # v6.3 (D31, R62 B5): the ONLY `-/` is the final one
def h_name(k):                                         # v6.3 (R62 B4(b)): whitelist m1h<k>_… names, k = region number
    return re.compile(r"^(@\[simp\] )?(private )?(theorem|lemma) m1h" + str(k) + r"_[A-Za-z0-9_']+( |$)")
G1B = comp("""macro macro_rules elab elab_rules syntax initialize builtin_initialize command_elab implemented_by extern
 run_cmd run_elab run_meta modifyEnv addDecl sorryAx ofReduceBool reduceBool trustCompiler skipKernelTC csimp export
 axiom sorry admit native_decide unsafe opaque notation infix infixl infixr prefix postfix declare_syntax_cat
 binder_predicate run_tac by_elab term_elab tactic simproc dsimproc delab app_unexpander init evalExpr evalConst
 evalTerm setEnv addDeclCore addDeclWithoutChecking Kernel IO native instance attribute set_option
 Lean System FilePath ST Ref Task dbgTrace dbg_trace polyrith plausible slim_check with_weak_namespace unseal
 writeModule importModules idbg bv_decide bv_check by_elabq from_lrat lrat_proof hint says
 unsafeBaseIO unsafeIO unsafeEIO unsafeCast unsafePerformIO irreducible_def alias
 config oracle preprocessors discharger do stop""".split())
# v6.3.1 G1B additions (last line): Jon R63 B7/D34, B8/D35. As a component ban, `do` also hits `foo_do` (fail closed).
# v6.3 G1B additions: last three lines (R62 §7.1 + census). G1B also applies UNSAFE_ANY, PCT_TOKEN, QMARK_IDENT
# (same regexes as G1A: an independent second pass over the same hole text, not an independent implementation).

PINNED_DECL = re.compile(r"^(?:noncomputable\s+)?(?:def|lemma|theorem)\s+(\S+)", re.M)
MARKER_TEXT = re.compile(r"-- ===== M1 HELPER REGION (BEGIN|END)")

def pinned_names(fixed):
    """Names declared in the pinned fixed segments, with `.{u}` stripped. Also TActLen from TActLen.provable."""
    text = b"".join(fixed).decode("utf-8")
    names = set()
    for m in PINNED_DECL.finditer(text):
        name = m.group(1).split(".{", 1)[0]
        names.add(name)
        if "." in name:
            names.add(name.split(".", 1)[0])
    return names

def shadows(name, pinned):
    """D25 belt (kept behind the m1h<k>_ whitelist): helper name N equals a pinned name, or a pinned name is N / N.<suffix>."""
    if name in pinned:
        return True
    prefix = name + "."
    return any(p == name or p.startswith(prefix) for p in pinned)

def check_forged_markers(text, where_prefix):
    for n, line in enumerate(text.split("\n")[:-1] if text.endswith("\n") else text.split("\n"), 1):
        if MARKER_TEXT.search(line):
            die(1, f"G1A REJECT: forged helper marker: {where_prefix} line {n}")

def setopt_value_ok(m):
    v = int(m.group(2))
    return SETOPT_MIN <= v <= SETOPT_MAX

def check_line_common(line, where):
    if len(line) > MAX_LINE_CHARS: die(1, f"G1A REJECT: line-too-long (>{MAX_LINE_CHARS} chars): {where}")
    if BAD_CHARS.search(line): die(1, f"G1A REJECT: bad-char: {where}")
    if GUILLEMET.search(line): die(1, f"G1A REJECT: guillemet-name: {where}")
    if '"' in line: die(1, f"G1A REJECT: string-literal: {where}")
    if HASH_CMD.search(line): die(1, f"G1A REJECT: hash-command: {where}")
    if UNSAFE_ANY.search(line): die(1, f"G1A REJECT: unsafe-substring: {where}")
    if PCT_TOKEN.search(line): die(1, f"G1A REJECT: percent-token: {where}")
    if QMARK_IDENT.search(line): die(1, f"G1A REJECT: question-mark identifier/tactic: {where}")
    if "set_option" in line:
        m = SETOPT_OK.match(line)
        if not m: die(1, f"G1A REJECT: set_option-form: {where}")
        if not setopt_value_ok(m): die(1, f"G1A REJECT: set_option-value outside {SETOPT_MIN}..{SETOPT_MAX}: {where}")
    if OPEN_KW.search(line) and not OPEN_OK.match(line): die(1, f"G1A REJECT: open-form: {where}")
    m = KW_ALL.search(line)
    if m: die(1, f"G1A REJECT: keyword '{m.group(0)}': {where}")
    m = COMP_ALL.search(line)
    if m: die(1, f"G1A REJECT: component '{m.group(0)}': {where}")
    m = DBG_PREFIX.search(line)
    if m: die(1, f"G1A REJECT: dbg-prefix '{m.group(0)}': {where}")

def check_bad_chars_whole(text, where_prefix):
    # v6.3.2 (Jon R631 N-d): BAD_CHARS over EVERY line of the hole, before any blank-line skip. Python's str.strip()
    # removes U+2028, U+0085, U+3000, ..., so a line made only of them was skipped by `if not line.strip(): continue`.
    for n, line in enumerate(text.split("\n"), 1):
        if BAD_CHARS.search(line): die(1, f"G1A REJECT: bad-char: {where_prefix} line {n}")

def check_body(text, label):
    if not text.endswith("\n") or not text.strip(): die(1, f"G1A REJECT: body {label} empty or not newline-terminated")
    if len(text.encode("utf-8")) > MAX_BODY_BYTES: die(1, f"G1A REJECT: size: body {label} > {MAX_BODY_BYTES} bytes")
    check_forged_markers(text, f"body {label}")
    check_bad_chars_whole(text, f"body {label}")          # v6.3.2 N-d
    for n, line in enumerate(text.split("\n")[:-1], 1):
        where = f"body {label} line {n}"
        if not line.strip(): continue
        if not line.startswith("  "): die(1, f"G1A REJECT: indent<2: {where}")
        if "/-" in line or "-/" in line: die(1, f"G1A REJECT: block-comment: {where}")
        if "@[" in line: die(1, f"G1A REJECT: attribute: {where}")
        check_line_common(line, where)
        m = KW_BODY.search(line)
        if m: die(1, f"G1A REJECT: keyword '{m.group(0)}' in body: {where}")

def is_trailer(line):
    """D32: forms that attach to the NEXT command. A region may not end in one (the next command is pinned)."""
    return bool(H_SIMP.match(line) or H_SETOPT.match(line) or H_DOC.match(line)
                or SETOPT_OK.match(line) or OPEN_OK.match(line) or line.lstrip().startswith("/--")
                or (line.lstrip().startswith("@[") and not H_DECL.match(line)))
    # v6.3.1 (Jon R63 N-a FP13): a complete one-line `@[simp] theorem m1h<k>_… := …` (an H_DECL) is not a trailer.

def check_helper(text, label, k, pinned):
    if text and not text.endswith("\n"): die(1, f"G1A REJECT: helper {label} not newline-terminated")
    if len(text.encode("utf-8")) > MAX_REGION_BYTES: die(1, f"G1A REJECT: size: helper {label} > {MAX_REGION_BYTES} bytes")
    check_forged_markers(text, f"helper {label}")
    check_bad_chars_whole(text, f"helper {label}")        # v6.3.2 N-d
    name_ok = h_name(k)
    lines = text.split("\n")[:-1] if text else []
    ndecl = 0
    for n, line in enumerate(lines, 1):
        where = f"helper {label} line {n}"
        if not line.strip(): continue
        if not line.startswith(" "):                      # column-0 line: must be an allowed form
            if line.startswith("--"):
                # v6.3.1 (Jon R63 B6/D33): no block-comment delimiter may appear on a `--` line (a `/-` opened on the
                # line before would make the rest of this line CODE: Lean/Parser/Basic.lean:537-558, :578-585);
                # `--` lines also get the `@[` check and KW_BODY, as a belt.
                if "/-" in line or "-/" in line: die(1, f"G1A REJECT: block-comment delimiter in -- line: {where}")
                if "@[" in line: die(1, f"G1A REJECT: attribute in -- line: {where}")
                check_line_common(line, where)
                mb = KW_BODY.search(line)
                if mb: die(1, f"G1A REJECT: keyword '{mb.group(0)}' in -- line: {where}")
                continue
            if H_DOC.match(line):
                # D31 (R62 B5): one-line docstring; the only `-/` is the last two chars; same checks as any other line
                # plus `@[` and KW_BODY; and the next non-blank line must be a declaration header.
                if line.count("/-") != 1 or line.count("-/") != 1: die(1, f"G1A REJECT: nested comment: {where}")
                if "@[" in line: die(1, f"G1A REJECT: attribute in docstring line: {where}")
                check_line_common(line, where)
                mb = KW_BODY.search(line)
                if mb: die(1, f"G1A REJECT: keyword '{mb.group(0)}' in docstring line: {where}")
                # v6.3.1 (Jon R63 N-a NEW6): `--` lines may sit between the docstring and its header.
                nxt = next((l for l in lines[n:] if l.strip() and not l.lstrip().startswith("--")), None)
                if nxt is None or not H_DECL.match(nxt):
                    die(1, f"G1A REJECT: docstring not immediately followed by a theorem/lemma header: {where}")
                continue
            if H_SIMP.match(line):
                nxt = next((l for l in lines[n:] if l.strip() and not l.lstrip().startswith("--")), None)
                if nxt is None or not H_DECL.match(nxt):
                    die(1, f"G1A REJECT: @[simp] not followed by a theorem/lemma header: {where}")
                if BAD_CHARS.search(line): die(1, f"G1A REJECT: bad-char: {where}")
                continue
            ms = H_SETOPT.match(line)
            if ms:
                if not setopt_value_ok(ms): die(1, f"G1A REJECT: set_option-value outside {SETOPT_MIN}..{SETOPT_MAX}: {where}")
                nxt = next((l for l in lines[n:] if l.strip() and not l.lstrip().startswith("--")), None)
                if nxt is None or not (H_DECL.match(nxt) or H_SIMP.match(nxt) or H_DOC.match(nxt) or H_SETOPT.match(nxt)):
                    die(1, f"G1A REJECT: set_option … in not followed by a helper declaration: {where}")
                if BAD_CHARS.search(line): die(1, f"G1A REJECT: bad-char: {where}")
                continue
            if H_DECL.match(line):
                # v6.3.1 (Jon R63 B6/D33): a header line may not open or close a block comment (G1A v6.3 l.287 had no
                # such check); `theorem m1h1_a : True := trivial /-` + `-- -/ @[attr] theorem X …` is REJECT here.
                if "/-" in line or "-/" in line: die(1, f"G1A REJECT: block-comment delimiter in header line: {where}")
                if not name_ok.match(line):
                    die(1, f"G1A REJECT: helper name not of the form m1h{k}_[A-Za-z0-9_']+ (region {k}): {where}")
                ndecl += 1
                if ndecl > MAX_DECLS_PER_REGION: die(1, f"G1A REJECT: size: more than {MAX_DECLS_PER_REGION} declarations in helper {label}")
                rest = re.sub(r"^(@\[simp\] )?(private )?(theorem|lemma) ", "", line)
                if "@[" in rest: die(1, f"G1A REJECT: attribute: {where}")
                name = rest.split()[0].split(".{", 1)[0]
                if shadows(name, pinned):                 # D25 belt behind the whitelist
                    die(1, f"G1A REJECT: helper shadows pinned name '{name}': {where}")
                check_line_common(rest, where)
                mb = KW_BODY.search(rest)
                if mb: die(1, f"G1A REJECT: keyword '{mb.group(0)}' after the header: {where}")
                continue
            die(1, f"G1A REJECT: column-0 form not allowed: {where}")
        if "/-" in line or "-/" in line: die(1, f"G1A REJECT: block-comment: {where}")
        if "@[" in line: die(1, f"G1A REJECT: attribute: {where}")
        check_line_common(line, where)
        m = KW_BODY.search(line)
        if m: die(1, f"G1A REJECT: keyword '{m.group(0)}' off column 0: {where}")
    # D32 (R62 B4(a), R61 N4): the last significant line (non-blank, not a `--` comment) must not be a trailer
    # (`@[simp]`, `set_option … in`, `open … in`, or a docstring), because it would attach to the pinned hole theorem.
    sig = [l for l in lines if l.strip() and not l.lstrip().startswith("--")]
    if sig and is_trailer(sig[-1]):
        die(1, f"G1A REJECT: dangling trailer at end of helper {label}: {sig[-1][:60]!r}")

def g1b(text, label):
    # tripwire: drop exactly-allowed set_option / @[simp] forms first, then any listed word = REJECT
    keep = []
    for line in text.split("\n"):
        if SETOPT_OK.match(line) or H_SIMP.match(line): continue
        keep.append(re.sub(r"^@\[simp\] ", "", line))
    joined = "\n".join(keep)
    m = G1B.search(joined)
    if m: die(1, f"G1B REJECT: tripwire '{m.group(0)}' in {label}")
    # v6.3.2: G1B also applies BAD_CHARS (Jon R631 N-d) and the dbg prefix ban (N-e).
    for rx, what in ((UNSAFE_ANY, "unsafe-substring"), (PCT_TOKEN, "percent-token"), (QMARK_IDENT, "question-mark"), (GUILLEMET, "guillemet"),
                     (BAD_CHARS, "bad-char"), (DBG_PREFIX, "dbg-prefix")):
        m = rx.search(joined)
        if m: die(1, f"G1B REJECT: tripwire {what} '{m.group(0)}' in {label}")

def hole_label(kind, kinds_so_far, tags, idx0):
    if kind == "helper":
        return f"region {tags[idx0]}"
    body_n = sum(1 for k in kinds_so_far[:idx0+1] if k == "body")
    return f"h{body_n}"

def main():
    if len(sys.argv) != 4: die(2, "G1A ERROR: usage")
    k = open(sys.argv[1], "rb").read()
    if hashlib.sha256(k).hexdigest() != sys.argv[2]: die(2, "G1A ERROR: skeleton sha mismatch")
    t = open(sys.argv[3], "rb").read()
    try: t.decode("utf-8")
    except UnicodeDecodeError: die(1, "G1A REJECT: not UTF-8")
    fixed, kinds, tags, official = split_skeleton(k)
    for line in official:
        c = t.count(line)
        if c != 1:
            die(1, f"G1A REJECT: official helper marker occurs {c} times (must be 1): {line!r}")
    def norm(b):
        return b if b.endswith(b"\n") else b + b"\n"
    official_n = set(map(norm, official))
    for kind, num, line, _off in marker_lines(t):
        if norm(line) not in official_n:
            die(1, f"G1A REJECT: forged helper marker: {line!r}")
    pinned = pinned_names(fixed)
    for i, f in enumerate(fixed):                           # uniqueness removes split ambiguity
        if t.count(f) != 1: die(1, f"G1A REJECT: fixed segment F{i} occurs {t.count(f)} times (must be 1)")
    if not t.startswith(fixed[0]) or not t.endswith(fixed[-1]): die(1, "G1A REJECT: file start/end differs from skeleton")
    holes, pos = [], len(fixed[0])
    for i in range(1, len(fixed)):
        j = t.index(fixed[i])
        if j < pos: die(1, f"G1A REJECT: fixed segment F{i} out of order")
        holes.append(t[pos:j].decode("utf-8")); pos = j + len(fixed[i])
    total = sum(len(h.encode("utf-8")) for h in holes)
    if total > MAX_TOTAL_BYTES: die(1, f"G1A REJECT: size: holes total {total} > {MAX_TOTAL_BYTES} bytes")
    for n, (h, kind) in enumerate(zip(holes, kinds)):
        label = hole_label(kind, kinds, tags, n)
        if kind == "body":
            check_body(h, label)
        else:
            check_helper(h, label, tags[n], pinned)
        g1b(h, label)
    print(f"G1A PASS (holes: {[len(h) for h in holes]} bytes; kinds {kinds})")
    sys.exit(0)

if __name__ == "__main__":
    main()
