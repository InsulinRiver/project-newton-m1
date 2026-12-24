#!/usr/bin/env python3
# m1check_export.py — Project Newton M1 v6.3.2, gate G4 (route iii), as a check over DATA (Jon review B3, l.64-78).
# DRAFT 2026-11-12 (Newton). UNTESTED: never run (only `ast.parse` was applied to it, for syntax). Trusted code; needs Jon's review.
# v6.3 changes (Jon R61 N6, R62 §7 items 4-5): names keyed by component tuples (no «»-collision ambiguity);
# per-kind schema checks with int-not-bool; `thm`/`def`/`opaque` must carry `value`; closure completeness (every
# referenced const is declared in the same export); any uncaught exception -> exit 2 (ERROR), never 1;
# (c7) D29 declaration census over the Solution export; (c8) no `safety: unsafe` def in the Solution export.
# Reads lean4export 15f6055e ndjson (format 3.1.0, format_ndjson.md f82a21e1). It imports no Lean, runs no Lean.
# Usage: m1check_export.py <solution_m1.ndjson> <challenge_G5_prebuild.ndjson>
#   solution_m1.ndjson        = LEAN_ABORT_ON_PANIC=1 lean4export M1Solution -- ArithS.M1Draft.m1 ArithS.M1Draft.m1V
#   challenge_G5_prebuild     = the G5 Challenge export taken BEFORE the Solution build (B2)
# Checks:
#  (c1) thm ArithS.M1Draft.m1: levelParams = []; type = const{ArithS.M1Draft.M1Prop, us=[]}
#  (c2) def ArithS.M1Draft.M1Prop: levelParams = []; type = sort(zero)
#  (c3) thm ArithS.M1Draft.m1V: levelParams = ["u"]; type = const{ArithS.M1Draft.M1PropV, us=[param "u"]}
#  (c4) def ArithS.M1Draft.M1PropV: levelParams = ["u"] exactly (explicit `.{u}`, no `universe` command); type = sort(zero)
#  (c5) every `axiom` record has a name in {propext, Classical.choice, Quot.sound} and isUnsafe = false (cross-check; G7 primary)
#  (c6) every declaration present in both exports has an identical structural hash (binder names/infos ignored, Woz B2 R-b)
#  (c7) census (D29, R61 N1): every Solution-export declaration in namespace ArithS.M1Draft (private prefix stripped) is
#       a skeleton name of the expected kind, an `m1h<k>_…` helper of kind thm (k = 1..6), or an auxiliary of one of
#       them (all trailing components in AUX_COMP). The AUX_COMP list is UNVERIFIED until one known-good export (Ben's OK).
#       Only declarations reachable from m1/m1V are in the export; unreachable extras cannot affect m1/m1V.
#  (c8) no def with safety "unsafe" and no opaque/inductive/ctor/rec with isUnsafe true in the Solution export (belt).
# Exit: 0 PASS ("M1CHECK-EXPORT PASS"), 1 REJECT, 2 ERROR (malformed input or internal error).
# v6.3.1 (Jon M1_V6_3_REPASS.md 0f05aa7c B9, §5 item 5): STRICT parsing. Duplicate JSON keys at any depth -> ERROR
# (object_pairs_hook); NaN/Infinity -> ERROR; every record must have EXACTLY one of the key sets that lean4export emits
# (two kinds, two name forms, an extra or a missing field -> ERROR). Top-level key sets mirror lean4export
# Export/Parse.lean:455-475 (parseItem); inner key sets mirror the pinned emitter Export.lean (1c60d571) and
# format_ndjson.md (f82a21e1). This is STRICTER than Parse.lean, whose inner parsers ignore extra fields.
# v6.3.2 (Jon M1_V6_3_1_REPASS.md 2cb372aa N-f, paper only; UNTESTED, never run): every inner SCALAR is type-checked per
# field against what the pinned emitter Export.lean (1c60d571) writes: Nat -> JSON integer >= 0 (need_int: name.num i l.109,
# bvar l.168, proj idx l.212, hints regular l.16, ind.type numParams/numIndices/numNested l.355-359, ctor cidx/numParams/
# numFields l.370-372, rec numParams/numIndices/numMotives/numMinors l.381-384, rule nfields l.408); Bool -> JSON true/false
# (need_bool: letE nondep l.206, isUnsafe l.249/276/362/373/387, isRec/isReflexive l.360-361, rec k l.386); enums -> exact
# strings (binderInfo l.7-11 at l.189/197, hints l.13-16, quot kind l.18-22, safety l.24-27); meta -> strings (l.418-426);
# natVal -> decimal numeral string (l.169 s!"{i}"). So `"numParams":"0"` and `"binderInfo":"bogus"` are ERROR 2.
# h() now hashes TYPE-TAGGED parts (v6.3.1 hashed str(p), so "0" and 0 collided, Jon N-f J17).
import hashlib, json, re, sys

ALLOWED_AX = {("propext",), ("Classical", "choice"), ("Quot", "sound")}
NS = ("ArithS", "M1Draft")
SKELETON_KIND = {
    ("boxCoreAt",): "def", ("boxCoreAtA",): "def", ("BoxAt",): "def", ("psiM",): "def", ("chi1",): "def",
    ("TActLen",): "def", ("totalSent",): "def", ("funcSent",): "def", ("Rep",): "def", ("certC1",): "def",
    ("certC2",): "def", ("hSent",): "def", ("b₁",): "def", ("b₂",): "def", ("M1Prop",): "def", ("M1PropV",): "def",
    ("BoxAt_gGraph",): "thm", ("eval_BoxAt_iff",): "thm", ("qd_overhead_le",): "thm", ("TActLen", "provable"): "thm",
    ("m1_reflection",): "thm", ("m1_guard",): "thm", ("m1_bounded_payor",): "thm", ("m1",): "thm", ("m1V",): "thm",
}
HELPER_RE = re.compile(r"^m1h[1-6]_[A-Za-z0-9_']+$")
AUX_COMP = re.compile(r"^(proof_\d+|eq_\d+|eq_def|match_\d+|_proof_\d+|_auxLemma|_simp_\d+|_spec_\d+)$")

def err(msg): print("M1CHECK-EXPORT ERROR: " + msg); sys.exit(2)
def rej(msg): print("M1CHECK-EXPORT REJECT: " + msg); sys.exit(1)

def is_int(x): return type(x) is int                 # bool is a subclass of int; type() check rejects it (R61 N6)
def need_int(x, where, what):
    if not is_int(x) or x < 0: err(f"{where}: {what} is not a non-negative integer: {x!r}")
    return x
def need_key(d, key, where):
    if not isinstance(d, dict) or key not in d: err(f"{where}: missing field {key!r}")
    return d[key]
def need_list(x, where, what):
    if not isinstance(x, list): err(f"{where}: {what} is not a list")
    return x
def need_bool(x, where, what):                       # v6.3.2 N-f: JSON true/false only (not 0/1, not "true")
    if type(x) is not bool: err(f"{where}: {what} is not a boolean: {x!r}")
    return x
def need_str(x, where, what):                        # v6.3.2 N-f
    if not isinstance(x, str): err(f"{where}: {what} is not a string: {x!r}")
    return x
def need_enum(x, allowed, where, what):              # v6.3.2 N-f
    if not (isinstance(x, str) and x in allowed): err(f"{where}: {what} is not one of {sorted(allowed)}: {x!r}")
    return x
BINDER_INFO = frozenset(("default", "implicit", "strictImplicit", "instImplicit"))   # Export.lean:7-11
NAT_DECIMAL = re.compile(r"(?:0|[1-9][0-9]*)")       # Export.lean:169 natVal = s!"{i}" (Nat.repr: no sign, no leading zero)
def show(t): return ".".join(str(c) for c in t) if t else "[anonymous]"

# ---- v6.3.1 strict key sets (Jon R63 B9) ------------------------------------------------------------------------
class DupKey(Exception): pass
class BadConst(Exception): pass
def no_dup_pairs(pairs):                             # json object_pairs_hook: a repeated key at ANY depth -> ERROR
    d = {}
    for k, v in pairs:
        if k in d: raise DupKey(k)
        d[k] = v
    return d
def no_nan(tok): raise BadConst(tok)                 # json parse_constant hook: NaN / Infinity / -Infinity -> ERROR
F = frozenset
# top level (Export/Parse.lean:455-475 parseItem; tag key "in"/"il"/"ie" added by Export.lean:91 setObjVal!)
TOP_NAME = {F(("in", "str")): "str", F(("in", "num")): "num"}
TOP_LEVEL = {F(("il", k)): k for k in ("succ", "max", "imax", "param")}
TOP_EXPR = {F(("ie", k)): k for k in ("bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal", "strVal", "mdata")}
TOP_DECL = {F((k,)): k for k in ("axiom", "def", "opaque", "thm", "quot", "inductive")}
TOP_META = F(("meta",))
# inner (Export.lean emitter line refs; format_ndjson.md)
KEYS = {
    "name.str": F(("pre", "str")),                                            # Export.lean:99-103
    "name.num": F(("pre", "i")),                                              # Export.lean:106-110
    "const": F(("name", "us")),                                               # Export.lean:172-176
    "app": F(("fn", "arg")),                                                  # Export.lean:178-182
    "lam": F(("name", "type", "body", "binderInfo")),                         # Export.lean:184-190
    "forallE": F(("name", "type", "body", "binderInfo")),                     # Export.lean:192-198
    "letE": F(("name", "type", "value", "body", "nondep")),                   # Export.lean:200-207
    "proj": F(("typeName", "idx", "struct")),                                 # Export.lean:209-214
    "axiom": F(("name", "levelParams", "type", "isUnsafe")),                  # Export.lean:245-250
    "def": F(("name", "levelParams", "type", "value", "hints", "safety", "all")),   # Export.lean:256-264
    "opaque": F(("name", "levelParams", "type", "value", "all", "isUnsafe")), # Export.lean:270-277
    "thm": F(("name", "levelParams", "type", "value", "all")),                # Export.lean:283-289
    "quot": F(("name", "levelParams", "type", "kind")),                       # Export.lean:299-304
    "inductive": F(("types", "ctors", "recs")),                               # Export.lean:390-394
    "ind.type": F(("name", "levelParams", "type", "numParams", "numIndices", "all", "ctors", "numNested",
                   "isRec", "isReflexive", "isUnsafe")),                      # Export.lean:351-363
    "ind.ctor": F(("name", "levelParams", "type", "induct", "cidx", "numParams", "numFields", "isUnsafe")),  # :365-374
    "ind.rec": F(("name", "levelParams", "type", "all", "numParams", "numIndices", "numMotives", "numMinors",
                  "rules", "k", "isUnsafe")),                                 # Export.lean:376-388
    "rec.rule": F(("ctor", "nfields", "rhs")),                                # Export.lean:405-410
    "meta": F(("exporter", "lean", "format")),                                # Export.lean:428-435
    "meta.exporter": F(("name", "version")), "meta.lean": F(("version", "githash")), "meta.format": F(("version",)),
}
def exact(d, what, where):
    """d must be a JSON object whose key set is exactly KEYS[what]; anything else -> ERROR (exit 2)."""
    if not isinstance(d, dict): err(f"{where}: {what} is not an object")
    if F(d) != KEYS[what]:
        err(f"{where}: {what} key set {sorted(d)} != expected {sorted(KEYS[what])} (extra/missing/duplicate-kind field)")
    return d

class Exp:
    def __init__(self, path):
        self.path = path
        self.names = [()]            # index 0 = anonymous; names are component tuples (str or int components)
        self.levels = [("zero",)]    # index 0 = zero
        self.lhash = [b"zero"]
        self.exprs = []
        self.ehash = []
        self.consts = []             # (name tuple, where) for every const expr (closure completeness)
        self.decls = {}              # name tuple -> (kind, record, hash)
        self.meta = None
        with open(path, "r", encoding="utf-8") as f:
            for ln, line in enumerate(f, 1):
                if not line.strip(): continue
                try: o = json.loads(line, object_pairs_hook=no_dup_pairs, parse_constant=no_nan)   # v6.3.1 B9
                except DupKey as e: err(f"{path}:{ln}: duplicate JSON key {e.args[0]!r}")
                except BadConst as e: err(f"{path}:{ln}: non-finite JSON constant {e.args[0]!r}")
                except ValueError: err(f"{path}:{ln}: not JSON")
                if not isinstance(o, dict): err(f"{path}:{ln}: record is not an object")
                self.add(o, f"{path}:{ln}")
        for name, where in self.consts:
            if name not in self.decls: err(f"{where}: const {show(name)} referenced but not declared in {path}")
    @staticmethod
    def enc(p):
        # v6.3.2 (Jon R631 N-f): type-tagged encoding of one hash part (v6.3.1 used str(p), so "0" == 0, "True" == True).
        # Strings are encoded STRICT UTF-8: a lone surrogate (impossible in a Lean String/Name) raises -> ERROR 2 (fail closed).
        if isinstance(p, bytes): return b"B" + p
        if type(p) is bool: return b"T" if p else b"F"
        if type(p) is int: return b"I" + str(p).encode()
        if isinstance(p, str): return b"S" + p.encode("utf-8")
        if isinstance(p, tuple): return b"N" + b"".join(len(e).to_bytes(8, "big") + e for e in map(Exp.enc, p))
        raise TypeError(f"hash part of unexpected type {type(p).__name__}")   # -> ERROR 2 via main's handler
    def h(self, *parts):
        m = hashlib.sha256()
        for p in parts:
            b = Exp.enc(p)
            m.update(len(b).to_bytes(8, "big")); m.update(b)
        return m.digest()
    def nm(self, i, where):
        need_int(i, where, "name index")
        if i >= len(self.names): err(f"{where}: bad name index {i}")
        return self.names[i]
    def lv(self, i, where):
        need_int(i, where, "level index")
        if i >= len(self.lhash): err(f"{where}: bad level index {i}")
        return self.lhash[i]
    def ex(self, i, where):
        need_int(i, where, "expr index")
        if i >= len(self.ehash): err(f"{where}: bad expr index {i}")
        return self.ehash[i]
    def add(self, o, where):
        ks = F(o)                                                                 # v6.3.1 B9: dispatch on the EXACT key set
        if ks == TOP_META:
            if self.meta is not None: err(f"{where}: second meta record")
            m = exact(o["meta"], "meta", where)
            exact(m["exporter"], "meta.exporter", where); exact(m["lean"], "meta.lean", where); exact(m["format"], "meta.format", where)
            for sub, keys in (("exporter", ("name", "version")), ("lean", ("version", "githash")), ("format", ("version",))):
                for kk in keys: need_str(m[sub][kk], where, f"meta.{sub}.{kk}")         # v6.3.2 N-f (Export.lean:418-426)
            self.meta = m; return
        if ks in TOP_NAME:
            if need_int(o["in"], where, "in") != len(self.names): err(f"{where}: name index not sequential")
            if TOP_NAME[ks] == "str":
                r = exact(o["str"], "name.str", where); pre = self.nm(r["pre"], where); s = r["str"]
                if not isinstance(s, str): err(f"{where}: name component is not a string")
                t = pre + (s,)
            else:
                r = exact(o["num"], "name.num", where); pre = self.nm(r["pre"], where)
                t = pre + (need_int(r["i"], where, "num component"),)
            self.names.append(t); return
        if ks in TOP_LEVEL:
            if need_int(o["il"], where, "il") != len(self.lhash): err(f"{where}: level index not sequential")
            k = TOP_LEVEL[ks]
            if k == "succ": v = ("succ", o["succ"]); hh = self.h("succ", self.lv(o["succ"], where))
            elif k in ("max", "imax"):
                xs = need_list(o[k], where, k)
                if len(xs) != 2: err(f"{where}: {k} needs 2 arguments")
                v = (k,) + tuple(xs); hh = self.h(k, *[self.lv(x, where) for x in xs])
            else: v = ("param", o["param"]); hh = self.h("param", self.nm(o["param"], where))
            self.levels.append(v); self.lhash.append(hh); return
        if ks in TOP_EXPR:
            if need_int(o["ie"], where, "ie") != len(self.ehash): err(f"{where}: expr index not sequential")
            k = TOP_EXPR[ks]
            if k == "bvar": v = ("bvar", need_int(o["bvar"], where, "bvar")); hh = self.h("bvar", o["bvar"])
            elif k == "sort": v = ("sort", o["sort"]); hh = self.h("sort", self.lv(o["sort"], where))
            elif k == "const":
                c = exact(o["const"], "const", where); ni = c["name"]; us = need_list(c["us"], where, "us")
                nt = self.nm(ni, where); v = ("const", ni, tuple(us))
                hh = self.h("const", nt, *[self.lv(u, where) for u in us])
                self.consts.append((nt, where))
            elif k == "app":
                b = exact(o["app"], "app", where); v = ("app",)
                hh = self.h("app", self.ex(b["fn"], where), self.ex(b["arg"], where))
            elif k in ("lam", "forallE"):
                b = exact(o[k], k, where); v = (k,)
                self.nm(b["name"], where); need_enum(b["binderInfo"], BINDER_INFO, where, f"{k} binderInfo")   # v6.3.2 N-f: checked, not hashed
                hh = self.h(k, self.ex(b["type"], where), self.ex(b["body"], where))   # binder name/info ignored (Woz B2 R-b)
            elif k == "letE":
                b = exact(o["letE"], "letE", where); v = ("letE",)
                self.nm(b["name"], where); need_bool(b["nondep"], where, "letE nondep")   # v6.3.2 N-f: checked, not hashed (as v6.3.1)
                hh = self.h("letE", self.ex(b["type"], where), self.ex(b["value"], where), self.ex(b["body"], where))
            elif k == "proj":
                b = exact(o["proj"], "proj", where); v = ("proj",)
                hh = self.h("proj", self.nm(b["typeName"], where), need_int(b["idx"], where, "idx"), self.ex(b["struct"], where))
            elif k == "natVal":
                if not isinstance(o["natVal"], str): err(f"{where}: natVal is not a string")
                if not NAT_DECIMAL.fullmatch(o["natVal"]): err(f"{where}: natVal is not a decimal numeral: {o['natVal']!r}")   # v6.3.2 N-f
                v = ("natVal",); hh = self.h("natVal", o["natVal"])
            elif k == "strVal":
                if not isinstance(o["strVal"], str): err(f"{where}: strVal is not a string")
                v = ("strVal",); hh = self.h("strVal", o["strVal"])
            else: err(f"{where}: mdata present (export must run without --export-mdata)")
            self.exprs.append(v); self.ehash.append(hh); return
        if ks not in TOP_DECL:
            err(f"{where}: unknown record (key set {sorted(o)}; expected exactly one lean4export record form)")
        k = TOP_DECL[ks]; d = exact(o[k], k, where)
        if k == "def":                                                            # v6.3.1 B9: enum fields (Parse.lean parseDefnInfo)
            hv = d["hints"]
            if not (hv in ("opaque", "abbrev") or (isinstance(hv, dict) and F(hv) == F(("regular",)) and is_int(hv["regular"]) and hv["regular"] >= 0)):
                err(f"{where}: def hints malformed: {hv!r}")
            if d["safety"] not in ("safe", "unsafe", "partial"): err(f"{where}: def safety malformed: {d['safety']!r}")
        if k == "quot" and d["kind"] not in ("type", "ctor", "lift", "ind"): err(f"{where}: quot kind malformed: {d['kind']!r}")
        if k == "inductive":
            parts = []
            for t in need_list(d["types"], where, "types"):
                exact(t, "ind.type", where)
                for f_ in ("numParams", "numIndices", "numNested"): need_int(t[f_], where, f"ind.type {f_}")      # v6.3.2 N-f
                for f_ in ("isRec", "isReflexive", "isUnsafe"): need_bool(t[f_], where, f"ind.type {f_}")
                parts.append(self.h("ind", self.nm(t["name"], where), *[self.nm(x, where) for x in need_list(t["levelParams"], where, "levelParams")],
                    self.ex(t["type"], where), t["numParams"], t["numIndices"],
                    *[self.nm(x, where) for x in need_list(t["all"], where, "all")], *[self.nm(x, where) for x in need_list(t["ctors"], where, "ctors")],
                    t["numNested"], t["isRec"], t["isUnsafe"], t["isReflexive"]))
            for c in need_list(d["ctors"], where, "ctors"):
                exact(c, "ind.ctor", where)
                for f_ in ("cidx", "numParams", "numFields"): need_int(c[f_], where, f"ind.ctor {f_}")             # v6.3.2 N-f
                need_bool(c["isUnsafe"], where, "ind.ctor isUnsafe")
                parts.append(self.h("ctor", self.nm(c["name"], where), *[self.nm(x, where) for x in need_list(c["levelParams"], where, "levelParams")],
                    self.ex(c["type"], where), self.nm(c["induct"], where), c["cidx"],
                    c["numParams"], c["numFields"], c["isUnsafe"]))
            for r in need_list(d["recs"], where, "recs"):
                exact(r, "ind.rec", where)
                for f_ in ("numParams", "numIndices", "numMotives", "numMinors"): need_int(r[f_], where, f"ind.rec {f_}")   # v6.3.2 N-f
                for f_ in ("k", "isUnsafe"): need_bool(r[f_], where, f"ind.rec {f_}")
                rules = [exact(q, "rec.rule", where) for q in need_list(r["rules"], where, "rules")]
                for q in rules: need_int(q["nfields"], where, "rec.rule nfields")                                    # v6.3.2 N-f
                parts.append(self.h("rec", self.nm(r["name"], where), *[self.nm(x, where) for x in need_list(r["levelParams"], where, "levelParams")],
                    self.ex(r["type"], where), *[self.nm(x, where) for x in need_list(r["all"], where, "all")],
                    r["numParams"], r["numIndices"], r["numMotives"], r["numMinors"],
                    *[self.h(self.nm(q["ctor"], where), q["nfields"], self.ex(q["rhs"], where)) for q in rules],
                    r["k"], r["isUnsafe"]))
            blk = self.h("inductive", *parts)
            for grp in ("types", "ctors", "recs"):
                for x in d[grp]: self.put(self.nm(x["name"], where), (k, x, blk), where)
            return
        name = self.nm(d["name"], where)
        lp = [self.nm(x, where) for x in need_list(d["levelParams"], where, "levelParams")]
        fields = [k, name, *lp, self.ex(d["type"], where)]
        if k in ("thm", "def", "opaque"):
            fields.append(self.ex(d["value"], where))                            # R61 N6: a thm without value is malformed (now: exact key set)
        if k in ("axiom", "opaque") and not isinstance(d["isUnsafe"], bool): err(f"{where}: {k} isUnsafe is not a boolean")
        for extra in ("hints", "safety", "isUnsafe", "kind"):
            if extra in d: fields.append(json.dumps(d[extra], sort_keys=True))
        if "all" in d: fields += [self.nm(x, where) for x in need_list(d["all"], where, "all")]
        self.put(name, (k, d, self.h(*fields)), where)
    def put(self, name, val, where):
        if name in self.decls: err(f"{where}: duplicate declaration {show(name)}")
        self.decls[name] = val

def need(e, name, kind):
    if name not in e.decls: rej(f"{show(name)} missing")
    k, d, _ = e.decls[name]
    if k != kind: rej(f"{show(name)} is {k}, expected {kind}")
    return d

def strip_private(t):
    # Lean private names: _private.<module components>.0.<real name>
    if t and t[0] == "_private":
        for i, c in enumerate(t):
            if c == 0: return t[i+1:]
    return t

def census(s):                                                                   # (c7)
    for name, (k, d, _) in s.decls.items():
        n = strip_private(name)
        if n[:2] != NS: continue
        rest = n[2:]
        if not rest: rej("census: declaration named exactly ArithS.M1Draft")
        base = None
        for cut in range(len(rest), 0, -1):
            head = rest[:cut]
            if head in SKELETON_KIND or (cut == 1 and isinstance(head[0], str) and HELPER_RE.match(head[0])):
                base = head; break
        if base is None: rej(f"census: unexpected declaration {show(name)}")
        tail = rest[len(base):]
        if any(not (isinstance(c, int) or AUX_COMP.match(c)) for c in tail):
            rej(f"census: unexpected auxiliary declaration {show(name)}")
        if not tail:
            want = SKELETON_KIND.get(base, "thm")                                # helpers must be theorems
            if k != want: rej(f"census: {show(name)} is {k}, expected {want}")

def main():
    if len(sys.argv) != 3: err("usage")
    s, c = Exp(sys.argv[1]), Exp(sys.argv[2])
    if s.meta is None or c.meta is None or s.meta != c.meta: rej("meta records missing or different (tool/toolchain mismatch)")
    m1 = need(s, NS + ("m1",), "thm")                                             # (c1)
    if m1["levelParams"] != []: rej("m1 has universe parameters")
    t = s.exprs[m1["type"]]
    if not (t[0] == "const" and s.names[t[1]] == NS + ("M1Prop",) and t[2] == ()): rej("type(m1) is not const M1Prop []")
    mp = need(s, NS + ("M1Prop",), "def")                                         # (c2)
    if mp["levelParams"] != [] or s.exprs[mp["type"]] != ("sort", 0): rej("M1Prop is not a level-free def of type Prop")
    m1v = need(s, NS + ("m1V",), "thm")                                           # (c3)
    if [s.names[x] for x in m1v["levelParams"]] != [("u",)]: rej("m1V levelParams != [u]")
    t = s.exprs[m1v["type"]]
    if not (t[0] == "const" and s.names[t[1]] == NS + ("M1PropV",) and len(t[2]) == 1): rej("type(m1V) is not const M1PropV [_]")
    lvl = s.levels[need_int(t[2][0], "m1V type", "level index")]
    if not (lvl[0] == "param" and s.names[lvl[1]] == ("u",)): rej("type(m1V) universe argument is not param u")
    mpv = need(s, NS + ("M1PropV",), "def")                                       # (c4)
    if [s.names[x] for x in mpv["levelParams"]] != [("u",)] or s.exprs[mpv["type"]] != ("sort", 0):
        rej("M1PropV is not a def.{u} (levelParams exactly [u]) of type Prop")
    for name, (k, d, _) in s.decls.items():                                       # (c5)
        if k == "axiom" and (name not in ALLOWED_AX or d.get("isUnsafe") is not False): rej(f"axiom not allowed: {show(name)}")
    for name, (k, d, _) in s.decls.items():                                       # (c8)
        if (k == "def" and d.get("safety") == "unsafe") or d.get("isUnsafe") is True: rej(f"unsafe declaration in Solution export: {show(name)}")
    for req in (NS + ("M1Prop",), NS + ("M1PropV",), *sorted(ALLOWED_AX)):
        if req not in c.decls: err(f"Challenge pre-build export lacks {show(req)}")
    bad = [n for n, (_, _, hh) in c.decls.items() if n in s.decls and s.decls[n][2] != hh]   # (c6)
    if bad: rej(f"{len(bad)} declarations differ between the Challenge pre-build export and the Solution export, e.g. {[show(b) for b in bad[:5]]}")
    census(s)                                                                     # (c7)
    print(f"M1CHECK-EXPORT PASS (solution decls {len(s.decls)}, challenge decls compared {len(c.decls)})")
    sys.exit(0)

if __name__ == "__main__":
    try:
        main()
    except SystemExit:
        raise
    except Exception as e:                                                        # R61 N6: any crash is ERROR (2), never REJECT (1)
        print(f"M1CHECK-EXPORT ERROR: internal: {type(e).__name__}: {e}")
        sys.exit(2)
