/-
  M1Challenge.lean — Project Newton M1, v6.1 CHALLENGE file (trusted side). Routes (ii) and (iii).
  DRAFT 2026-11-12 (Newton). UNTESTED SYNTAX THROUGHOUT. NOT BUILT. NOT ELABORATED. NOT TYPE-CHECKED.
  Nothing here was run through lean, lake, lean4export, nanoda, leanchecker, comparator or landrun.

  CONSTRUCTION (byte-level): [this preface] ++ [m1_draft/M1Statement.lean v5.1, sha256 f041b628…f33f2, every
  byte] ++ [the v6 appendix, byte-identical to m1_v6/M1Challenge.lean after its v5.1 bytes: `M1Prop`, `m1`]
  ++ [v6.1 appendix: `M1PropV.{u}`, `m1V.{u}` (Jon review B5)]. Pinned by content sha256 (gate G0, ACCEPTANCE v3).
  M1Prop hash boundary (Jon review l.18-19): from the line `[doc-comment] v6 route (iii) pin.` through the line ending
  `p)))` INCLUDING its newline and EXCLUDING the following blank line = 4af8fbf0…3dc7.
  Trusted (comparator README assumption 1): this file, its import closure (59 local files pinned in ACCEPTANCE
  v3 A3, plus Foundation 58c76ac8, Mathlib 0df444a3, Lean v4.33.1) and the lakefiles.
  Route (ii) theorem targets: ArithS.M1Draft.{BoxAt_gGraph, eval_BoxAt_iff, TActLen.provable, qd_overhead_le,
  m1_reflection, m1_guard, m1_bounded_payor, m1, m1V}. Route (iii) targets: ArithS.M1Draft.m1 and m1V.
-/
/-
  M1Statement.lean — Milestone 1 (M1, "Bounded Payor") Lean STATEMENT file.

  VERSION: v5.1 (2026-11-12, comment-only: axiom-base wording) after v5 (2026-11-12, comment-only, from v4 a57a9a3a). v4 = M1Statement.v4_a57a9a3a.lean; v3 (2026-10-23). It applies Jon's M1_STATEMENT_REVIEW.md (sha c7d56262, SIGN WITH FIXES: B1, B2,
  B3, N1, N6) and Turing's B2 ruling (10:02Z: the headline carries the ∀N₅ conjunct).
  v2 = M1Statement.v2_33a6929a.lean (after Turing's rulings 09:52Z); v1 = M1Statement.v1_657c7a0c.lean.
  STATUS: DRAFT. NOT BUILT. NOT ELABORATED. NOT TYPE-CHECKED. Nothing in this file has been
  run through lean/lake. Every proof is `sorry` except `TActLen.provable` (paper proof, unelaborated). Written by Newton (executor) 2026-10-23 from
  PAYOR_BOUNDED_DRAFT.md v3.7.3 (sha256 af80650e…5587, §1–§2, l.270–505) and
  MILESTONE_1B_SCOPE.md v4 (sha256 63b47d26…9d36), against the route-b tree
  /workspace/woz/direction_x/routeb_build/repo/arith (read-only; file shas match ROUTEB_SRC_PINS v2:
  InstV d586364d, Prep b1f03100, ProperBound 90953fe5, CutV 8a67be6d, BewV edf5db72, Family 86f5a8c7).
  Every route-b name used below was found by `rg` in that tree; file:line in M1_STATEMENT_NOTES.md §a.
  Names DEFINED here are defined in this file and are not route-b names. Syntax that copies a route-b pattern but
  has not been elaborated is marked `-- UNTESTED SYNTAX`.

  PURPOSE. Fix the exact formal target of M1 for Jon's check before any build.

  PROSE STATEMENT (PAYOR draft l.436–450, Theorem M1, v3; S := TAct, measure := route-b `proofLen`, tree-like):
    Fix p(−) and represented f, g (Σ₁ graphs that S proves total and single-valued, H-rep).
    ψ(k) := □_{f(k)} p(k) → p(k);  χ₁ := p → ψ;  λ(k) := |binNumeral k| + 1;
    b₁ = b₁(N₁, p, ψ) := N₁ + 8|χ₁| + 10(|p| + |ψ|) + 17 (N₁ = length of an S-proof of ∀k χ₁(k));
    b₂ = b₂(ψ) := 8|ψ| + 8.
    If  (H)   S ⊢_{≤N_H} ∀k ( □_{g(k)} ψ(k) → p(k) ),
        (C1)  S ⊢_{≤L₁} ∀k>K₁ ( f(k) + b₁·λ(k) ≤ g(k) ),
        (C2′) S ⊢ ∀k>K₂ ( N₅′ + b₂·λ(k) ≤ g(k) ),  N₅′ the length of the S-proof of ∀k ψ(k) built in §3
              (Lean: any such length; see the headline's ∀N₅ part),
    then S ⊢ ∀k>K₂ p(k)  (k̂ = K₂).
  Here □_t φ(k) is `LenBoxUnbounded TAct t (instB ⌜φ⌝ k)` with t read through the GRAPH of the budget
  function (graph convention), exactly as route-b's `Box_g` (Prep.lean:577) does for t = gBudget.

  FORMAL SPLIT (this file; three theorems kept, Turing ruling 8).
    HEADLINE: `m1_bounded_payor` = Theorem M1 = (∃N₅′ part) ∧ (∀N₅ part), per Turing 10:02Z.
      The ∃N₅′ part IS a free-size witness: `TActLen` is monotone in N, so N₅′ can be inflated, which
      only weakens k̂ = K₂. It stays non-vacuous because b₁ > b₂, so C1 leaves room for C2′ at some K₂.
      The ∀N₅ part (= m1_guard's form) is the full-strength statement: it holds at the shortest proof,
      and at the §3 proof.
    `m1_reflection`: H + C1 ⇒ S ⊢ ∀k ψ(k) (the Payor step plus the finite-case block, M1.3). This carries
      the mathematical content.
    `m1_guard`: H + any real proof length N₅ of ∀k ψ + C2′ at N₅ ⇒ the guarded conclusion. NEAR-TRIVIAL on
      the semantic route (QD + mono + H, then completeness); it is stated separately only to expose N₅.
    Length bounds N_H (on H) and L₁ (on C1) are carried as hypotheses `TActLen N_H …`, `TActLen L₁ …`, matching the
    prose (Jon recheck §3 item 3).

  STATEMENT CHOICES (Turing rulings 09:52Z).
    1. Theory: TAct throughout (H-rep, certificates, conclusions), matching the prose. A TAct↔PA
       equivalence for ℒₒᵣ-sentences is a SEPARATE LATER LEMMA. It is NOT assumed or used here.
    2. H-rep: `Rep gG` (total + single-valued) in all three theorems. `Rep fG` only in `m1_reflection` and
       `m1_bounded_payor`, where the finite-case block uses it. `m1_guard` never uses f's graph beyond ψ.
    3. Measure: route-b tree-like `proofLen` ONLY.
    4. Constants: b₁, b₂ explicit; N₅′ existential, plus a ∀N₅ conjunct in the headline (Turing 10:02Z).
       A "∀ b ≥ b₁" form is a possible later corollary. In proofs, b₁, b₂ and formulaLenMeta ψ are fixed
       (huge) numbers: never unfold, decide or norm_num them (Jon N5).
    5. Certificates: universal form (∀ v, G(v,k) → …) together with full Rep. Under Rep it coincides with
       the existential form, and it blocks the p = ⊥ vacuity (an empty graph).
    6. Threshold: "k > K" is `leF ↑(K+1) #0`, matching route-b's `pblt` (Package.lean:195).
    7. λ(k) = exact numeral length |binNumeral k| + 1. The bit-length version (via
       `termLen_binNumeral_le_V`, Family.lean:103) is a later corollary.

  OUT OF SCOPE (declared). Hilbert-style / dag proof-length measures; PA_bin (and any transfer to it,
  M1-1); TAct↔PA conservativity.

  FORMAL vs INFORMAL. Formal (once proved): the six sorried declarations below (M1 proper =
  m1_reflection, m1_guard, m1_bounded_payor), for TAct and route-b tree-like `proofLen` only.
  Informal / NOT claimed here: anything out of scope above; any explicit value of N₅′ or k̂ (standard
  but inexplicit, PAYOR §2.2); necessity of the internal certificates (OPEN); anything in the
  dotted/binary-naming (C-a) regime (M1 uses the unary ⌜χ⌝ constant, as `Box_g` does).
  BRIDGE (notes §f, R1 chosen): `TActLen.provable : TActLen N σ → TAct ⊢ σ` is stated and proved below
  (decoding of a standard proof code; no reflection). It has not been elaborated.

  INTENDED AXIOM BASE: {propext, Classical.choice, Quot.sound} — to be checked by `#print axioms` after a
  build (NOT run). No new `axiom` declarations; no `opaque` constants; no `native_decide`.
  #print axioms must be exactly ⊆ {propext, Classical.choice, Quot.sound} (PRIMARY check). In particular it
  must not show Foundation's declared Δ₁ axioms (`ISigma1_delta1Definable`, `PA_delta1Definable`), present at
  947950e8 and absent at our 58c76ac8; the guard is kept in case the pin moves (Jon wording, Turing 02:35Z).
  Read-only scan of the whole 58c76ac8 tree (201 .lean files): 0 `axiom` declarations
  (m1_paper/axiom_scan/AXIOM_SCAN.md).

  SCOPE DISCLAIMER. Nothing here bears on P vs NP, on proof-complexity lower bounds, or on general
  self-verification / self-trust of agents. It is one bounded-provability theorem for one theory
  (TAct = PA + two action constants) and one length measure.

  RELATION TO PRIOR ART (Jon, PRIOR_ART_M1_RECHECK.md sha256 587e07d7…8130, verdict PARTIAL; Turing: GO WITH FIXES).
  Wording rule (Turing): any novelty is "not found in what we read", never "new".
  - Not a corollary or special case of Critch, arXiv 1602.04184v5 Thm 3 (PBLT; Löb-shaped hypothesis,
    uses the parametric diagonal lemma and bounded inner necessitation). M1's conclusion is reachable from
    route-b `pblt`/`pblt_uniformF` (Package.lean:195, Family.lean:660) only WITH LOSS (needs g ≥ j₀ + poly(λ),
    j₀ inexplicit). JSL 84(4):1368–1381 (2019) body is paywalled: its theorem numbering is UNVERIFIED.
  - Pudlák 1986/1987/1998 supply bounded D1 only; no Löb or Payor schema.
  - Not found in what we read: a stated-and-proved bounded Payor schema with hypothesis
    ∀k(□_{g(k)}(□_{f(k)}p(k)→p(k))→p(k)), internal certificates f + b₁λ ≤*_S g and N₅′ + b₂λ ≤*_S g,
    explicit linear b₁, b₂ (b₁ explicit relative to N₁), no diagonal lemma, and no D3 on the semantic-D1 route.
    The Duclaux et al. ICML-2026 workshop paper was NOT read (OpenReview 403); if it or the JSL body has a
    Payor form, this must be re-run. Bounded Payor was pre-announced without proof (Critch, Payor, 2023);
    MAIS O20 lists it as open.
  - Limits: k̂ = K₂ and N₅′ are inexplicit (O20's "explicit k̂" not delivered); TAct only (PA_bin OPEN);
    the finite-case block uses H-Δ₁ (beyond O20's nec/QD/ID premise); D3-free only on the semantic route;
    the proof is a sketch and this file is NOT COMPILED.
  - The l.506 Corollary ("proposed answer for O20") is NOT stated here. At most it is a TAct-only partial
    step toward O20.
  - namin/lean-loeb @072f3c1d (Lean, 2026-07): its 8 headline theorems (Loeb.lean:82–168) are UNBOUNDED-provability
    results, short corollaries of Foundation `löb_theorem` at σ := ⊥ (over HBL + diagonalization). No proof length, no
    Payor form, no b₁/b₂; it does not state or imply m1_reflection (Jon, RESTART_STEP2_SCREEN.md b652a872 §0 item 1, §3).
  - Ford, arXiv 2611.13697 (Isabelle/HOL): unbounded Gödel II for RGA/IGA and every "Gödel extension", without D2.
    Unbounded (0 hits for proof length / Payor / Critch); not a scoop; it does not bear on M1's bounded Payor (same source, §2 table).

  OPEN DEPENDENCY: `BoxAt` (below) is defined in this file; it is not in route-b. No route-b length,
  semantics or Δ₁-decision lemma exists for it. `eval_BoxAt_iff` and `BoxAt_gGraph` are sorried here; the
  finite-case block also needs a Δ₁ decision of BoxAt at standard k (via `lenBoxUnbounded_iff_lenBox`,
  ProperBound.lean:790, plus H-rep). All of M1 depends on these.
-/
import ArithS.Assembly.Prep        -- Box_g, boxCore, gGraph, lenBoxUnbounded_of_proof; transitively InstV, CutV, Diag
import ArithS.Loeb.NumeralFacts    -- leF; transitively InstV
-- (v3, Jon N6) These two are exactly the imports of ArithS.Assembly.Family (Family.lean:1–2, rg), so the
-- import closure is unchanged minus Family itself. No statement uses a Family-only name.

namespace ArithS
namespace M1Draft

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. The box at a represented budget (generalizes route-b `boxCore`/`Box_g`, Prep.lean:569–578) -/

/-- `n k ↦ ∃ a, F(a, k) ∧ bewB a n k`; `#0` the CODE slot `n`, `#1` the budget variable `k`
(route-b convention, Prep.lean:565–569). `F` is the Σ₁ graph `y k` of the budget function. -/
noncomputable def boxCoreAt (F : 𝚺₁.Semisentence 2) : Semisentence ℒₒᵣ 2 :=
  “n k. ∃ a, !F a k ∧ !bewBDef a n k”                                    -- UNTESTED SYNTAX (`!F` with a variable F: pattern of Bew.lean:41)

noncomputable def boxCoreAtA (F : 𝚺₁.Semisentence 2) : Semisentence LAct 2 :=
  Semiformula.lMap emb (boxCoreAt F)

/-- OPEN DEPENDENCY (not route-b; no length lemma). `BoxAt F χ (k)` := "□_{F(k)} χ(k)": the `k`-instance of `⌜χ⌝` (unary Gödel numeral, a constant)
has a `TAct`-proof code of `proofLen ≤` the `F`-value at `k`. Same shape as `Box_g` (Prep.lean:577). -/
noncomputable def BoxAt (F : 𝚺₁.Semisentence 2) (χ : Semisentence LAct 1) : Semisentence LAct 1 :=
  boxCoreAtA F ⇜ ![Semiterm.lMap emb (⌜χ⌝ : ArithmeticSemiterm Empty 1), #0]

/-- Anchor to route-b: at `F = gGraph`, `BoxAt` is `Box_g` (expected `rfl`). -/
lemma BoxAt_gGraph (χ : Semisentence LAct 1) : BoxAt gGraph χ = Box_g χ := by
  sorry

/-- Semantics (mirror of `eval_Box_g_iff`, Prep.lean:592): if `F` defines the function `f` in `V`, then
`BoxAt F χ (k) ↔ LenBoxUnbounded TAct (f k) (instB ⌜χ⌝ k)` in every `LAct`-structure with standard reduct. -/
theorem eval_BoxAt_iff (F : 𝚺₁.Semisentence 2) (f : V → V) (hf : 𝚺₁-Function₁[V] f via F)
    (χ : Semisentence LAct 1) (S : Structure LAct V) (hS : Structure.lMap emb S = standardModel V) (k : V) :
    Semiformula.Eval (s := S) ![k] Empty.elim (BoxAt F χ) ↔
      LenBoxUnbounded TAct (f k) (instB (⌜χ⌝ : V) k) := by
  sorry

/-! ### 2. The M1 formulas -/

/-- ψ(k) := □_{f(k)} p(k) → p(k). -/
noncomputable def psiM (p : Semisentence LAct 1) (fG : 𝚺₁.Semisentence 2) : Semisentence LAct 1 :=
  BoxAt fG p 🡒 p

/-- χ₁ := p → ψ (a tautology template). -/
noncomputable def chi1 (p : Semisentence LAct 1) (fG : 𝚺₁.Semisentence 2) : Semisentence LAct 1 :=
  p 🡒 psiM p fG

/-! ### 3. Length-bounded provability at ℕ, representability, and the internal certificates -/

/-- `TAct ⊢_{≤N} σ`: a `TAct`-proof code of `⌜σ⌝` at `ℕ` with route-b `proofLen ≤ N` (the form of
`lenBoxUnbounded_of_proof`, Prep.lean:687, which gives `TAct ⊢ σ → ∃ N, TActLen N σ`).
Monotone in `N` (upward-closed). It is the ℕ-level analogue of route-b `ProvableLen` (Theory/Symmetry.lean:25). -/
def TActLen (N : ℕ) (σ : Sentence LAct) : Prop := LenBoxUnbounded TAct N (⌜σ⌝ : ℕ)

/-- Meta-level bridge (R1, Jon review §1): a standard proof code at ℕ is a real proof. This is decoding,
not reflection. Unfolds `LenBoxUnbounded` (CutV.lean:158) to `∃ d, Proof … ∧ …`, then applies Foundation
`Provable.sound` (FirstOrder/Bootstrapping/Syntax/Proof/Coding.lean:391, namespace
`FFL.FirstOrder.Arithmetic.Bootstrapping`; `Provable` = `∃ d, Proof T d φ`, Syntax/Proof/Basic.lean:473).
Route-b's inline precedent is `provable_iff_provable.mp h.provable` (Cells/RedCell.lean:72, Bridge/Agent.lean:107).
NOT ELABORATED. -/
lemma TActLen.provable {N : ℕ} {σ : Sentence LAct} (h : TActLen N σ) : TAct ⊢ σ := by
  obtain ⟨d, hd, -⟩ := h
  exact FFL.FirstOrder.Arithmetic.Bootstrapping.Provable.sound ⟨d, hd⟩

/-- `F` is total: ∀k ∃y F(y, k). -/
noncomputable def totalSent (F : 𝚺₁.Semisentence 2) : ArithmeticSentence :=
  “∀ k, ∃ y, !F y k”                                                      -- UNTESTED SYNTAX

/-- `F` is single-valued. -/
noncomputable def funcSent (F : 𝚺₁.Semisentence 2) : ArithmeticSentence :=
  “∀ k y z, !F y k → !F z k → y = z”                                      -- UNTESTED SYNTAX

/-- H-rep (prose l.293–294: "S proves total and single-valued"), S = TAct (ruling 1), via `lMap emb`
(shape of `tact_proves_instSentence`, InstV.lean:548). Not replaced by a `𝗣𝗔 ⊢` form: the TAct↔PA
equivalence is a separate later lemma and is not assumed. -/
def Rep (F : 𝚺₁.Semisentence 2) : Prop :=
  (TAct ⊢ Semiformula.lMap emb (totalSent F)) ∧ (TAct ⊢ Semiformula.lMap emb (funcSent F))

/-- (C1) body at coefficient `b`, threshold `K`: ∀k>K, f(k) + b·λ(k) ≤ g(k), λ(k) = |binNumeral k| + 1
(numeral and `termLen` through their Σ₁ graphs, as in `instSentence`, InstV.lean:522). The UNIVERSAL form
in u and v (ruling 5): under `Rep fG`, `Rep gG` it is TAct-equivalent to the existential form. -/
noncomputable def certC1 (fG gG : 𝚺₁.Semisentence 2) (b K : ℕ) : ArithmeticSentence :=
  “∀ k, ↑K < k → ∀ t, !binNumeralGraph t k → ∀ lt, !(termLenGraph LAct) lt t →
     ∀ u, !fG u k → ∀ v, !gG v k → u + ↑b * (lt + 1) ≤ v”                  -- UNTESTED SYNTAX (`↑m` numeral: BinderNotation.lean:182; precedent Necessitation/Lib/Bridge.lean:342)

/-- (C2′) body at additive constant `N`, coefficient `b`, threshold `K`: ∀k>K, N + b·λ(k) ≤ g(k).
Universal in v; non-vacuous because of `Rep gG` (totality of g). -/
noncomputable def certC2 (gG : 𝚺₁.Semisentence 2) (N b K : ℕ) : ArithmeticSentence :=
  “∀ k, ↑K < k → ∀ t, !binNumeralGraph t k → ∀ lt, !(termLenGraph LAct) lt t →
     ∀ v, !gG v k → ↑N + ↑b * (lt + 1) ≤ v”                                -- UNTESTED SYNTAX (`↑m`, as above)

/-- The (H) sentence ∀k(□_{g(k)} ψ(k) → p(k)). -/
noncomputable def hSent (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2) : Sentence LAct :=
  ∀¹ (BoxAt gG (psiM p fG) 🡒 p)

/-! ### 4. The constants (PAYOR draft §2.2, l.474–483; copied, not re-derived).
Signatures follow the prose dependencies (Jon recheck §3 items 1–2): b₁ = b₁(N₁, p, ψ), b₂ = b₂(ψ);
M1 uses them at ψ := psiM p fG, so f enters only through ψ. -/

/-- b₁ := N₁ + 8|χ₁| + 10(|p| + |ψ|) + 17 with χ₁ = p → ψ; template lengths `formulaLenMeta` (MetaLength.lean:66). -/
noncomputable def b₁ (N₁ : ℕ) (p ψ : Semisentence LAct 1) : ℕ :=
  N₁ + 8 * formulaLenMeta ((p 🡒 ψ : Semisentence LAct 1) : Semiproposition LAct 1)
    + 10 * (formulaLenMeta (p : Semiproposition LAct 1) + formulaLenMeta (ψ : Semiproposition LAct 1)) + 17

/-- b₂ := 8|ψ| + 8. -/
noncomputable def b₂ (ψ : Semisentence LAct 1) : ℕ :=
  8 * formulaLenMeta (ψ : Semiproposition LAct 1) + 8

/-- Sanity: b₂·λ dominates the QD overhead of `lenBoxUnbounded_instB_V'` (InstV.lean:431), with
`c = |ψ|`, `L = |binNumeral k|`. Pure arithmetic in `V`. -/
lemma qd_overhead_le (N c L : V) :
    N + 5 * (c * L) + 3 * c + L + 7 ≤ N + (8 * c + 8) * (L + 1) := by
  sorry

/-! ### 5. The M1 theorems (PAYOR draft l.436–450). The l.506 Corollary ("proposed answer for O20") is
deliberately NOT stated here: at most it is a TAct-only partial step toward O20 (NOTES §c, §d). -/

/-- **M1-a (reflection: Payor step + M1.3 finite-case block, §3 steps 1–5c).** From (H) with a proof of
length N_H, any proof of ∀k χ₁(k) of length N₁, and (C1) at b₁(N₁, p, ψ) with a proof of length L₁:
`TAct ⊢ ∀k ψ(k)`, UNGUARDED. `hf` is USED: in the finite-case block (standard k ≤ K₁), totality plus
single-valuedness make the witness a in BoxAt fG at k̄ the standard value f(k̄) in every model. -/
theorem m1_reflection (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (hf : Rep fG) (hg : Rep gG)
    (N_H : ℕ) (hH : TActLen N_H (hSent p fG gG))
    (N₁ : ℕ) (hN₁ : TActLen N₁ (∀¹ chi1 p fG))
    (K₁ L₁ : ℕ) (hC1 : TActLen L₁ (Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁))) :
    TAct ⊢ ∀¹ (psiM p fG) := by
  sorry

/-- **M1-b (the external guard, §3 steps 6–8).** From (H), ANY proof length N₅ of ∀k ψ(k), and (C2′) at
N₅: `TAct ⊢ ∀k (K₂+1 ≤ k → p(k))`. Universal in N₅, so it holds in particular for the §3 proof.
NEAR-TRIVIAL on the semantic route (QD + mono + H). No `Rep fG`: f occurs only inside ψ, and its graph
is never used. -/
theorem m1_guard (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (hg : Rep gG)
    (N_H : ℕ) (hH : TActLen N_H (hSent p fG gG))
    (N₅ : ℕ) (hN₅ : TActLen N₅ (∀¹ psiM p fG))
    (K₂ : ℕ) (hC2 : TAct ⊢ Semiformula.lMap emb (certC2 gG N₅ (b₂ (psiM p fG)) K₂)) :
    TAct ⊢ ∀¹ ((leF (↑(K₂ + 1)) #0 : Semisentence LAct 1) 🡒 p) := by    -- `leF ↑c #0` pattern: Package.lean:195
  sorry

/-- **HEADLINE. Theorem M1 (Bounded Payor, parametric, internal-certificate form).** Under H-rep, (H) at
length N_H, χ₁ at length N₁ and (C1) at length L₁:
(∃ part) there is N₅′ with `TActLen N₅' (∀¹ ψ)` such that for every K₂ with (C2′) at N₅′, `TAct ⊢ ∀k>K₂ p(k)`;
(∀ part, Turing 10:02Z) for EVERY N₅ with `TActLen N₅ (∀¹ ψ)` and every K₂ with (C2′) at N₅, the same holds.
The ∃ witness is FREE IN SIZE (TActLen is monotone in N, so N₅′ can be inflated, weakening k̂). It is kept
for the prose shape and stays non-vacuous because b₁ > b₂. The ∀ part is the full-strength form; it also
covers the §3 proof's length and the shortest one. N₅′ and k̂ are inexplicit (PAYOR §2.2). -/
theorem m1_bounded_payor (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (hf : Rep fG) (hg : Rep gG)
    (N_H : ℕ) (hH : TActLen N_H (hSent p fG gG))
    (N₁ : ℕ) (hN₁ : TActLen N₁ (∀¹ chi1 p fG))
    (K₁ L₁ : ℕ) (hC1 : TActLen L₁ (Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁))) :
    (∃ N₅' : ℕ, TActLen N₅' (∀¹ psiM p fG) ∧
      ∀ K₂ : ℕ, (TAct ⊢ Semiformula.lMap emb (certC2 gG N₅' (b₂ (psiM p fG)) K₂)) →
        TAct ⊢ ∀¹ ((leF (↑(K₂ + 1)) #0 : Semisentence LAct 1) 🡒 p)) ∧
    (∀ N₅ : ℕ, TActLen N₅ (∀¹ psiM p fG) →
      ∀ K₂ : ℕ, (TAct ⊢ Semiformula.lMap emb (certC2 gG N₅ (b₂ (psiM p fG)) K₂)) →
        TAct ⊢ ∀¹ ((leF (↑(K₂ + 1)) #0 : Semisentence LAct 1) 🡒 p)) := by
  -- intended: ∃ part: m1_reflection, then `lenBoxUnbounded_of_proof` (Prep.lean:687), then m1_guard;
  --           ∀ part: m1_guard directly (hg, hH)
  sorry

end M1Draft
end ArithS

/- ===== v6 APPENDIX (route (iii) pin; not part of v5.1). Everything above this line is v5.1 verbatim. ===== -/
namespace ArithS
namespace M1Draft

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

/-- v6 route (iii) pin. `M1Prop` bundles the five V-free pinned statements of v5.1, in v5.1 order, each
the forall-closure of the declaration's binders exactly as written above: BoxAt_gGraph, TActLen.provable,
m1_reflection, m1_guard, m1_bounded_payor. NOT included: eval_BoxAt_iff and qd_overhead_le (they quantify
over `V : Type*`, so they would give `M1Prop` a universe parameter; they remain comparator targets in
route (ii), and in route (iii) their proofs are forced only through the axioms subset check on `m1`).
UNTESTED SYNTAX. -/
def M1Prop : Prop :=
  (∀ χ : Semisentence LAct 1, BoxAt gGraph χ = Box_g χ) ∧
  (∀ (N : ℕ) (σ : Sentence LAct), TActLen N σ → TAct ⊢ σ) ∧
  (∀ (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2),
    Rep fG → Rep gG →
    ∀ N_H : ℕ, TActLen N_H (hSent p fG gG) →
    ∀ N₁ : ℕ, TActLen N₁ (∀¹ chi1 p fG) →
    ∀ K₁ L₁ : ℕ, TActLen L₁ (Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁)) →
    TAct ⊢ ∀¹ (psiM p fG)) ∧
  (∀ (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2),
    Rep gG →
    ∀ N_H : ℕ, TActLen N_H (hSent p fG gG) →
    ∀ N₅ : ℕ, TActLen N₅ (∀¹ psiM p fG) →
    ∀ K₂ : ℕ, (TAct ⊢ Semiformula.lMap emb (certC2 gG N₅ (b₂ (psiM p fG)) K₂)) →
    TAct ⊢ ∀¹ ((leF (↑(K₂ + 1)) #0 : Semisentence LAct 1) 🡒 p)) ∧
  (∀ (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2),
    Rep fG → Rep gG →
    ∀ N_H : ℕ, TActLen N_H (hSent p fG gG) →
    ∀ N₁ : ℕ, TActLen N₁ (∀¹ chi1 p fG) →
    ∀ K₁ L₁ : ℕ, TActLen L₁ (Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁)) →
    (∃ N₅' : ℕ, TActLen N₅' (∀¹ psiM p fG) ∧
      ∀ K₂ : ℕ, (TAct ⊢ Semiformula.lMap emb (certC2 gG N₅' (b₂ (psiM p fG)) K₂)) →
        TAct ⊢ ∀¹ ((leF (↑(K₂ + 1)) #0 : Semisentence LAct 1) 🡒 p)) ∧
    (∀ N₅ : ℕ, TActLen N₅ (∀¹ psiM p fG) →
      ∀ K₂ : ℕ, (TAct ⊢ Semiformula.lMap emb (certC2 gG N₅ (b₂ (psiM p fG)) K₂)) →
        TAct ⊢ ∀¹ ((leF (↑(K₂ + 1)) #0 : Semisentence LAct 1) 🡒 p)))

/-- Route (iii) target. Placeholder body in the Challenge (the Challenge is never checked for axioms). -/
theorem m1 : M1Prop := by
  sorry

end M1Draft
end ArithS

/- ===== v6.1 APPENDIX (B5 option (b)). Not part of v5.1 or v6. ===== -/
namespace ArithS
namespace M1Draft

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

/-- v6.1 route (iii) pin, universe-polymorphic part (Jon review B5, option (b), l.90-99). `M1PropV.{u}` bundles
the two V-generic v5.1 statements, eval_BoxAt_iff then qd_overhead_le, each the forall-closure of v5.1's
`variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]` binders (with `Type u` for `Type*`) followed by the
declaration's own binders, hypotheses turned into `→`. Level parameters must be exactly [u]. Byte-identical in
Challenge and Solution. Explicit `.{u}` is used and NO `universe u` command (declaring both is expected to be a
Lean error; Jon's spec l.94 wrote both). UNTESTED SYNTAX. -/
def M1PropV.{u} : Prop :=
  (∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
    ∀ (F : 𝚺₁.Semisentence 2) (f : V → V), (𝚺₁-Function₁[V] f via F) →
    ∀ (χ : Semisentence LAct 1) (S : Structure LAct V), Structure.lMap emb S = standardModel V →
    ∀ k : V,
      (Semiformula.Eval (s := S) ![k] Empty.elim (BoxAt F χ) ↔
        LenBoxUnbounded TAct (f k) (instB (⌜χ⌝ : V) k))) ∧
  (∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
    ∀ N c L : V, N + 5 * (c * L) + 3 * c + L + 7 ≤ N + (8 * c + 8) * (L + 1))

/-- Route (iii) target, universe-polymorphic. Placeholder body in the Challenge. -/
theorem m1V.{u} : M1PropV.{u} := by
  sorry

end M1Draft
end ArithS
