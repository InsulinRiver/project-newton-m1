/-
  M1Solution.lean — Project Newton M1, v6.2 SOLUTION skeleton (untrusted side). This file, byte for byte, is
  the PINNED SKELETON of gate G1A (ACCEPTANCE v4 section 4): a submitted Solution may differ from it ONLY inside
  the six one-line proof holes and inside the six numbered helper regions (one immediately before each hole).
  DRAFT 2026-11-12 (Newton). UNTESTED SYNTAX THROUGHOUT. NOT BUILT. NOT ELABORATED. NOT TYPE-CHECKED.
  The six v5.1 proof holes are still open, so this skeleton must be REJECTED as it stands (planted case D18).

  CONSTRUCTION: [this preface] ++ [v5.1 code region, sha256 985e2bc6…d8fe, with SIX blocks inserted: for each
  proof hole, the two numbered helper-region marker lines plus one blank line, immediately before that hole's
  docstring] ++ [v6 Solution appendix with `unfold M1Prop` replaced by `delta M1Prop`] ++ [v6.1 appendix:
  `M1PropV.{u}`, byte-identical to the Challenge, and `m1V.{u}`]. Deleting the six blocks restores the v5.1
  code region. The v6.1 single helper region after b₂ is replaced by these six (Turing 2026-11-13 03:05Z).
  M1Challenge is not among its imports and the imports cannot change (they lie in fixed text). The proof
  phase fills only the holes and helper regions. Extra imports (Family, Khat) would be an explicit, reviewed
  change of this pinned skeleton (Jon review l.140), not a free choice. `.{u}` is kept; `universe u` is Jon's.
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

-- ===== M1 HELPER REGION BEGIN 1 (v6.2 gate G1A hole h1: see ACCEPTANCE v4 section 4) =====
-- ===== M1 HELPER REGION END 1 =====

/-- Anchor to route-b: at `F = gGraph`, `BoxAt` is `Box_g` (expected `rfl`). -/
lemma BoxAt_gGraph (χ : Semisentence LAct 1) : BoxAt gGraph χ = Box_g χ := by
  rfl

-- ===== M1 HELPER REGION BEGIN 2 (v6.2 gate G1A hole h2: see ACCEPTANCE v4 section 4) =====
-- ===== M1 HELPER REGION END 2 =====

/-- Semantics (mirror of `eval_Box_g_iff`, Prep.lean:592): if `F` defines the function `f` in `V`, then
`BoxAt F χ (k) ↔ LenBoxUnbounded TAct (f k) (instB ⌜χ⌝ k)` in every `LAct`-structure with standard reduct. -/
theorem eval_BoxAt_iff (F : 𝚺₁.Semisentence 2) (f : V → V) (hf : 𝚺₁-Function₁[V] f via F)
    (χ : Semisentence LAct 1) (S : Structure LAct V) (hS : Structure.lMap emb S = standardModel V) (k : V) :
    Semiformula.Eval (s := S) ![k] Empty.elim (BoxAt F χ) ↔
      LenBoxUnbounded TAct (f k) (instB (⌜χ⌝ : V) k) := by
  have : 𝚺₁-Function₁[V] f via F := hf
  rw [BoxAt, Semiformula.eval_substs, val_vec_gödel S hS χ k]
  unfold boxCoreAtA
  rw [Semiformula.eval_lMap, hS]
  simp [boxCoreAt, bewB]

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

-- ===== M1 HELPER REGION BEGIN 3 (v6.2 gate G1A hole h3: see ACCEPTANCE v4 section 4) =====
-- ===== M1 HELPER REGION END 3 =====

/-- Sanity: b₂·λ dominates the QD overhead of `lenBoxUnbounded_instB_V'` (InstV.lean:431), with
`c = |ψ|`, `L = |binNumeral k|`. Pure arithmetic in `V`. -/
lemma qd_overhead_le (N c L : V) :
    N + 5 * (c * L) + 3 * c + L + 7 ≤ N + (8 * c + 8) * (L + 1) := by
  have h : N + (8 * c + 8) * (L + 1) =
      (N + 5 * (c * L) + 3 * c + L + 7) + (3 * (c * L) + 5 * c + 7 * L + 1) := by
    ring
  rw [h]
  exact le_self_add

/-! ### 5. The M1 theorems (PAYOR draft l.436–450). The l.506 Corollary ("proposed answer for O20") is
deliberately NOT stated here: at most it is a TAct-only partial step toward O20 (NOTES §c, §d). -/

-- ===== M1 HELPER REGION BEGIN 4 (v6.2 gate G1A hole h4: see ACCEPTANCE v4 section 4) =====
/-- Clean-room proof that `stdReading M` satisfies every axiom of `TAct`:
the two action axioms via their evaluation lemmas, the two constant-inequality axioms
via `0 ≠ 1` in any `PA`-model, and the embedded `PA` axioms via `stdReading_lMap_emb`. -/
theorem m1h4_stdReading_models_TAct (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    (stdReading M).toStruc ⊧* TAct := by
  rw [Semantics.modelsSet_iff]
  intro φ hφ
  cases hφ with
  | inl h =>
      subst h
      exact eval_actionAxiom_stdReading
  | inr h =>
      cases h with
      | inl h =>
          subst h
          exact eval_actionAxiom'_stdReading
      | inr h =>
          cases h with
          | inl h =>
              subst h
              show Semiformula.Eval (s := stdReading M) ![] Empty.elim constNe
              rw [constNe, Semiformula.eval_nrel]
              exact zero_ne_one (α := M)
          | inr h =>
              cases h with
              | inl h =>
                  subst h
                  show Semiformula.Eval (s := stdReading M) ![] Empty.elim constNe'
                  rw [constNe', Semiformula.eval_nrel]
                  exact one_ne_zero (α := M)
              | inr h =>
                  rcases h with ⟨σ, hσ, rfl⟩
                  rw [Semiformula.models_lMap (s₂ := stdReading M) (Φ := emb), stdReading_lMap_emb]
                  exact Theory.models M 𝗣𝗔 hσ

/-- Clean-room proof that `swappedReading M` models `TAct`, by pulling back `TAct`
along the `swap` involution via `lMap_swap_mem_TAct` and `m1h4_stdReading_models_TAct`. -/
theorem m1h4_swappedReading_models_TAct (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    (swappedReading M).toStruc ⊧* TAct := by
  rw [Semantics.modelsSet_iff]
  intro φ hφ
  change (Structure.lMap swap (stdReading M)).toStruc ⊧ φ
  rw [← Semiformula.models_lMap (s₂ := stdReading M) (Φ := swap)]
  exact Semantics.modelsSet_iff.mp (m1h4_stdReading_models_TAct M) (lMap_swap_mem_TAct hφ)
/-- G8.1 (G8_PAPER v1.1 sec 2.3): BoxAt unfolds to an internal budget witness and a box at that budget. -/
lemma m1h4_eval_BoxAt_exists {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (F : 𝚺₁.Semisentence 2) (χ : Semisentence LAct 1)
    (S : Structure LAct M) (hS : Structure.lMap emb S = standardModel M) (k : M) :
    Semiformula.Eval (s := S) ![k] Empty.elim (BoxAt F χ) ↔
      ∃ a : M, F.val.Evalb (M := M) ![a, k] ∧ LenBoxUnbounded TAct a (instB (⌜χ⌝ : M) k) := by
  -- pattern of eval_Box_g_iff, Prep.lean:592-599; the final simp is UNVERIFIED when F is a free parameter (Jon N5)
  rw [BoxAt, Semiformula.eval_substs, val_vec_gödel S hS χ k]
  unfold boxCoreAtA
  rw [Semiformula.eval_lMap, hS]
  simp [boxCoreAt, bewB]

/-- G8.2: TAct-provable totality gives a standard value at every standard argument (via models_TAct at the naturals). -/
lemma m1h4_nat_value_of_total (F : 𝚺₁.Semisentence 2)
    (h : TAct ⊢ Semiformula.lMap emb (totalSent F)) (j : ℕ) :
    ∃ y : ℕ, F.val.Evalb (M := ℕ) ![y, j] := by
  have h1 : ℕ↓[LAct] ⊧ Semiformula.lMap emb (totalSent F) := models_of_provable models_TAct h
  have h2 : ℕ↓[ℒₒᵣ] ⊧ totalSent F := (models_lMap_emb (totalSent F)).mp h1
  have h3 : ∀ k : ℕ, ∃ y : ℕ, F.val.Evalb (M := ℕ) ![y, k] := by
    simpa [models_iff, totalSent] using h2
  exact h3 j

/-- Sigma-1 upward transfer of the budget graph from the naturals to M (Absoluteness.lean:35). -/
lemma m1h4_cast_eval_sigma {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (F : 𝚺₁.Semisentence 2) (y j : ℕ) (h : F.val.Evalb (M := ℕ) ![y, j]) :
    F.val.Evalb (M := M) ![(y : M), (j : M)] := by
  have h' := sigmaOne_upward_absolute M F ![y, j] h
  have e : (Nat.cast ∘ ![y, j] : Fin 2 → M) = ![(y : M), (j : M)] := by
    funext i; fin_cases i <;> rfl
  rwa [e] at h'

/-- G8.3: TAct-provable single-valuedness holds in any S with standard reduct that models TAct. -/
lemma m1h4_funcSent_in_model {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (F : 𝚺₁.Semisentence 2) (h : TAct ⊢ Semiformula.lMap emb (funcSent F))
    (S : Structure LAct M) (hS : Structure.lMap emb S = standardModel M) (hT : S.toStruc ⊧* TAct)
    {y z k : M} (hy : F.val.Evalb (M := M) ![y, k]) (hz : F.val.Evalb (M := M) ![z, k]) : y = z := by
  have h1 : S.toStruc ⊧ Semiformula.lMap emb (funcSent F) :=
    Semantics.consequence_iff.mp (Theory.Proof.sound h) hT
  have h2 : (Structure.lMap emb S).toStruc ⊧ funcSent F :=
    (Semiformula.models_lMap (s₂ := S) (Φ := emb) (σ := funcSent F)).mp h1
  rw [hS] at h2
  have h3 : ∀ k y z : M, F.val.Evalb (M := M) ![y, k] → F.val.Evalb (M := M) ![z, k] → y = z := by
    simpa [models_iff, funcSent] using h2
  exact h3 k y z hy hz

/-- G5: Delta-1 downward transfer of LenBox at standard arguments (LenBox.defined is one formula at both models). -/
lemma m1h4_lenBox_nat_of_cast {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (a c : ℕ) (h : LenBox TAct (a : M) (c : M)) : LenBox TAct a c := by
  have h' := Defined.shigmaOne_absolute M
    (LenBox.defined (V := ℕ) TAct) (LenBox.defined (V := M) TAct) ![a, c]
  have e : (Nat.cast ∘ ![a, c] : Fin 2 → M) = ![(a : M), (c : M)] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h'
  exact h'.mpr h

/-- G7: substituting the binary numeral of j evaluates like the assignment j. -/
lemma m1h4_eval_subst_binNumeralMeta {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (S : Structure LAct M) (hS : Structure.lMap emb S = standardModel M) (p : Semisentence LAct 1) (j : ℕ) :
    Semiformula.Eval (s := S) ![] Empty.elim (p ⇜ ![Semiterm.lMap emb (binNumeralMeta j)]) ↔
      Semiformula.Eval (s := S) ![(j : M)] Empty.elim p := by
  rw [Semiformula.eval_substs]
  have e : (Semiterm.val (s := S) ![] Empty.elim ∘ ![Semiterm.lMap emb (binNumeralMeta j)] : Fin 1 → M) = ![(j : M)] := by
    funext i; fin_cases i
    change (Semiterm.lMap emb (binNumeralMeta j)).val (s := S) ![] Empty.elim = (j : M)
    rw [Semiterm.val_lMap, hS]
    exact val_binNumeralMeta_V (V := M) j
  rw [e]

/-- G8 (G8_PAPER v1.1, G8_ATTACK 589f473c): a box at a standard budget and a standard argument is sound in S. -/
lemma m1h4_std_case_of_boxAt {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (p : Semisentence LAct 1) (fG : 𝚺₁.Semisentence 2) (hf : Rep fG)
    (S : Structure LAct M) (hS : Structure.lMap emb S = standardModel M)
    (hT : S.toStruc ⊧* TAct)
    (j : ℕ) :
    Semiformula.Eval (s := S) ![(j : M)] Empty.elim (BoxAt fG p) →
      Semiformula.Eval (s := S) ![(j : M)] Empty.elim p := by
  intro h0
  obtain ⟨a, haF, haBox⟩ := (m1h4_eval_BoxAt_exists fG p S hS (j : M)).mp h0
  obtain ⟨y₀, hy₀⟩ := m1h4_nat_value_of_total fG hf.1 j
  have hy₀M := m1h4_cast_eval_sigma (M := M) fG y₀ j hy₀
  have ha : a = (y₀ : M) := m1h4_funcSent_in_model fG hf.2 S hS hT haF hy₀M
  subst ha
  have hq : instB (⌜p⌝ : M) (j : M) =
      ((⌜(p ⇜ ![Semiterm.lMap emb (binNumeralMeta j)] : Sentence LAct)⌝ : ℕ) : M) := by
    rw [quote_instB (V := M) p j, Sentence.coe_quote_eq_quote]
  rw [hq, lenBoxUnbounded_iff_lenBox] at haBox
  have hN : TActLen y₀ (p ⇜ ![Semiterm.lMap emb (binNumeralMeta j)] : Sentence LAct) :=
    (lenBoxUnbounded_iff_lenBox _ _).mpr (m1h4_lenBox_nat_of_cast y₀ _ haBox)
  have h10 : S.toStruc ⊧ (p ⇜ ![Semiterm.lMap emb (binNumeralMeta j)] : Sentence LAct) :=
    Semantics.consequence_iff.mp (Theory.Proof.sound hN.provable) hT
  exact (m1h4_eval_subst_binNumeralMeta S hS p j).mp h10
-- ===== M1 HELPER REGION END 4 =====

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
  let ψ : Semisentence LAct 1 := psiM p fG
  let χ₁ : Semisentence LAct 1 := chi1 p fG
  have hS_step : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
      (S : Structure LAct M) (hS : Structure.lMap emb S = standardModel M)
      (hT : S.toStruc ⊧* TAct),
      Semiformula.Eval (s := S) ![] Empty.elim (∀¹ ψ) := by
    intro M _ _ S hS hT
    have hflen_eq : ∀ (φ : Semisentence LAct 1),
        formulaLen LAct (⌜φ⌝ : M) = (formulaLenMeta (φ : Semiproposition LAct 1) : M) := by
      intro φ
      have habs := DefinedFunction.shigmaOne_absolute_func M
        (formulaLen.defined (V := ℕ) (L := LAct))
        (formulaLen.defined (V := M) (L := LAct)) ![(⌜φ⌝ : ℕ)]
      have e : (Nat.cast ∘ ![(⌜φ⌝ : ℕ)] : Fin 1 → M) = ![(⌜φ⌝ : M)] := by
        funext i; fin_cases i
        exact Sentence.coe_quote_eq_quote φ
      rw [e] at habs
      have hnat := formulaLen_quote_semisentence φ
      simpa [hnat] using habs.symm
    have hex_nat : ∀ (n : ℕ) (x : M), x ≤ (n : M) → ∃ j : ℕ, x = (j : M) := by
      intro n
      induction n with
      | zero =>
        intro x hx
        exact ⟨0, le_antisymm hx zero_le⟩
      | succ n ih =>
        intro x hx
        rcases eq_or_lt_of_le hx with rfl | hlt
        · exact ⟨n + 1, rfl⟩
        · have hle : x ≤ (n : M) := by
            push_cast at hlt
            exact lt_succ_iff_le.mp hlt
          exact ih x hle
    simp [ψ, psiM]
    intro k hBoxF
    rcases le_or_gt k (K₁ : M) with hk_le | hK₁
    · -- Finite-case block (standard k ≤ K₁): G8
      obtain ⟨j, rfl⟩ := hex_nat K₁ k hk_le
      exact m1h4_std_case_of_boxAt p fG hf S hS hT j hBoxF
    · -- Payor step (k > K₁): QD(χ₁) + Cut + (C1) + (H)
      obtain ⟨u, hu, hBoxU⟩ := (m1h4_eval_BoxAt_exists fG p S hS k).mp hBoxF
      -- 1. Transfer N₁-bounded proof of ∀¹ χ₁ to M and apply QD
      have hN₁M : LenBoxUnbounded TAct (N₁ : M) (^∀ (⌜χ₁⌝ : M)) := by
        rw [← quote_all_sentence (V := M) χ₁]
        exact lenBoxUnbounded_of_nat (V := M) N₁ (∀¹ χ₁) hN₁
      have hχ₁_sf : IsSemiformula LAct 1 (⌜χ₁⌝ : M) := by
        rw [Sentence.quote_def]; simp
      have hQD := lenBoxUnbounded_instB_V' hχ₁_sf hN₁M (k := k)
      rw [hflen_eq χ₁] at hQD
      have hQD' : LenBoxUnbounded TAct
          ((N₁ : M) + (8 * (formulaLenMeta (χ₁ : Semiproposition LAct 1) : M) + 8) *
            (termLen LAct (binNumeral k) + 1))
          (Bootstrapping.imp LAct (instB (⌜p⌝ : M) k) (instB (⌜ψ⌝ : M) k)) := by
        rw [← instB_quote_imp p ψ k]
        exact lenBoxUnbounded_mono_V
          (qd_overhead_le (N₁ : M) (formulaLenMeta (χ₁ : Semiproposition LAct 1) : M)
            (termLen LAct (binNumeral k)))
          hQD
      -- 2. Apply Cut (modus ponens) with hBoxU
      have hCut := lenBoxUnbounded_cut_V_TAct _ _ _ _
        (isFormula_instB_quote p k) (isFormula_instB_quote ψ k) hQD' hBoxU
      -- 3. Bound instB lengths and dominate with u + b₁(N₁, p, ψ)·(|binNumeral k| + 1)
      have hlen_p : formulaLen LAct (instB (⌜p⌝ : M) k) ≤
          (formulaLenMeta (p : Semiproposition LAct 1) : M) * termLen LAct (binNumeral k) := by
        have h1 := formulaLen_instB_le (by rw [Sentence.quote_def]; simp : IsSemiformula LAct 1 (⌜p⌝ : M)) k
        rwa [hflen_eq p] at h1
      have hlen_ψ : formulaLen LAct (instB (⌜ψ⌝ : M) k) ≤
          (formulaLenMeta (ψ : Semiproposition LAct 1) : M) * termLen LAct (binNumeral k) := by
        have h1 := formulaLen_instB_le (by rw [Sentence.quote_def]; simp : IsSemiformula LAct 1 (⌜ψ⌝ : M)) k
        rwa [hflen_eq ψ] at h1
      have hCut_le :
          ((N₁ : M) + (8 * (formulaLenMeta (χ₁ : Semiproposition LAct 1) : M) + 8) *
            (termLen LAct (binNumeral k) + 1)) + u +
          10 * (formulaLen LAct (instB (⌜p⌝ : M) k) + formulaLen LAct (instB (⌜ψ⌝ : M) k)) + 9 ≤
          u + ((b₁ N₁ p ψ : ℕ) : M) * (termLen LAct (binNumeral k) + 1) := by
        set cχ : M := (formulaLenMeta (χ₁ : Semiproposition LAct 1) : M)
        set cp : M := (formulaLenMeta (p : Semiproposition LAct 1) : M)
        set cψ : M := (formulaLenMeta (ψ : Semiproposition LAct 1) : M)
        set L : M := termLen LAct (binNumeral k)
        have hstep1 :
            ((N₁ : M) + (8 * cχ + 8) * (L + 1)) + u +
            10 * (formulaLen LAct (instB (⌜p⌝ : M) k) + formulaLen LAct (instB (⌜ψ⌝ : M) k)) + 9 ≤
            ((N₁ : M) + (8 * cχ + 8) * (L + 1)) + u + 10 * (cp * L + cψ * L) + 9 := by
          gcongr
        have hb₁ : ((b₁ N₁ p ψ : ℕ) : M) = (N₁ : M) + 8 * cχ + 10 * (cp + cψ) + 17 := by
          unfold b₁; push_cast; rfl
        have hstep2 :
            ((N₁ : M) + (8 * cχ + 8) * (L + 1)) + u + 10 * (cp * L + cψ * L) + 9 ≤
            u + ((N₁ : M) + 8 * cχ + 10 * (cp + cψ) + 17) * (L + 1) := by
          have heq : u + ((N₁ : M) + 8 * cχ + 10 * (cp + cψ) + 17) * (L + 1) =
              (((N₁ : M) + (8 * cχ + 8) * (L + 1)) + u + 10 * (cp * L + cψ * L) + 9) +
              ((N₁ : M) * L + 10 * (cp + cψ) + 9 * L) := by
            ring
          rw [heq]
          exact le_self_add
        rw [hb₁]
        exact le_trans hstep1 hstep2
      have hBox_b₁ : LenBoxUnbounded TAct
          (u + ((b₁ N₁ p ψ : ℕ) : M) * (termLen LAct (binNumeral k) + 1))
          (instB (⌜ψ⌝ : M) k) :=
        lenBoxUnbounded_mono_V hCut_le hCut
      -- 4. Totality of gG in M gives witness v with gG(v, k)
      have htot1 : S.toStruc ⊧ Semiformula.lMap emb (totalSent gG) :=
        Semantics.consequence_iff.mp (Theory.Proof.sound hg.1) hT
      have htot2 : (Structure.lMap emb S).toStruc ⊧ totalSent gG :=
        (Semiformula.models_lMap (s₂ := S) (Φ := emb) (σ := totalSent gG)).mp htot1
      rw [hS] at htot2
      have htot3 : ∀ x : M, ∃ v : M, gG.val.Evalb (M := M) ![v, x] := by
        simpa [models_iff, totalSent] using htot2
      obtain ⟨v, hv⟩ := htot3 k
      -- 5. Certificate (C1) in M gives u + b₁(N₁, p, ψ)·(|binNumeral k| + 1) ≤ v
      have hc1 : S.toStruc ⊧ Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p ψ) K₁) :=
        Semantics.consequence_iff.mp (Theory.Proof.sound hC1.provable) hT
      have hc2 : (Structure.lMap emb S).toStruc ⊧ certC1 fG gG (b₁ N₁ p ψ) K₁ :=
        (Semiformula.models_lMap (s₂ := S) (Φ := emb) (σ := certC1 fG gG (b₁ N₁ p ψ) K₁)).mp hc1
      rw [hS] at hc2
      have hbound : u + ((b₁ N₁ p ψ : ℕ) : M) * (termLen LAct (binNumeral k) + 1) ≤ v := by
        simp [models_iff, certC1, numeral_eq_natCast] at hc2
        exact hc2 k hK₁ u hu v hv
      -- 6. Monotonicity + BoxAt semantics + (H)
      have hBoxV : LenBoxUnbounded TAct v (instB (⌜ψ⌝ : M) k) :=
        lenBoxUnbounded_mono_V hbound hBox_b₁
      have hBoxAt : Semiformula.Eval (s := S) ![k] Empty.elim (BoxAt gG ψ) :=
        (m1h4_eval_BoxAt_exists gG ψ S hS k).mpr ⟨v, hv, hBoxV⟩
      have hHS : S.toStruc ⊧ hSent p fG gG :=
        Semantics.consequence_iff.mp (Theory.Proof.sound hH.provable) hT
      have hHk : Semiformula.Eval (s := S) ![k] Empty.elim (BoxAt gG ψ) →
          Semiformula.Eval (s := S) ![k] Empty.elim p := by
        have hH0 : Semiformula.Eval (s := S) ![] Empty.elim (∀¹ (BoxAt gG ψ 🡒 p)) := hHS
        simp at hH0
        exact hH0 k
      exact hHk hBoxAt
  exact TAct_complete_of_readings _ fun M _ _ ↦
    ⟨hS_step M (stdReading M) stdReading_lMap_emb (m1h4_stdReading_models_TAct M),
     hS_step M (swappedReading M) swappedReading_lMap_emb (m1h4_swappedReading_models_TAct M)⟩

-- ===== M1 HELPER REGION BEGIN 5 (v6.2 gate G1A hole h5: see ACCEPTANCE v4 section 4) =====
-- ===== M1 HELPER REGION END 5 =====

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
  let ψ : Semisentence LAct 1 := psiM p fG
  have hS_step : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
      (S : Structure LAct M) (hS : Structure.lMap emb S = standardModel M)
      (hT : S.toStruc ⊧* TAct),
      Semiformula.Eval (s := S) ![] Empty.elim
        (∀¹ ((leF (↑(K₂ + 1)) #0 : Semisentence LAct 1) 🡒 p)) := by
    intro M _ _ S hS hT
    simp
    intro k hk_le
    -- 1. Extract (K₂ : M) < k from leF (↑(K₂ + 1)) #0
    have hK₂ : (K₂ : M) < k := by
      have h_eq : (leF (↑(K₂ + 1)) #0 : Semisentence LAct 1) =
          Semiformula.lMap emb (leF (↑(K₂ + 1)) #0 : Semisentence ℒₒᵣ 1) := by
        rw [lMap_emb_leF, lMap_emb_numeral]
        simp
      rw [h_eq, Semiformula.eval_lMap, hS] at hk_le
      have hle : ((K₂ + 1 : ℕ) : M) ≤ k := by
        have hdisj : ((K₂ + 1 : ℕ) : M) = k ∨ ((K₂ + 1 : ℕ) : M) < k := by
          simpa [leF, numeral_eq_natCast] using hk_le
        exact le_iff_eq_or_lt.mpr hdisj
      have hlt : (K₂ : M) < ((K₂ + 1 : ℕ) : M) := by
        push_cast
        exact lt_add_one (K₂ : M)
      exact lt_of_lt_of_le hlt hle
    -- 2. Transfer N₅-bounded proof of ∀¹ ψ to M and apply QD (lenBoxUnbounded_instB_V')
    have hN₅M : LenBoxUnbounded TAct (N₅ : M) (^∀ (⌜ψ⌝ : M)) := by
      rw [← quote_all_sentence (V := M) ψ]
      exact lenBoxUnbounded_of_nat (V := M) N₅ (∀¹ ψ) hN₅
    have hψ_sf : IsSemiformula LAct 1 (⌜ψ⌝ : M) := by
      rw [Sentence.quote_def]; simp
    have hQD := lenBoxUnbounded_instB_V' hψ_sf hN₅M (k := k)
    -- 3. Identify formulaLen LAct (⌜ψ⌝ : M) = (formulaLenMeta ψ : M)
    have hflen : formulaLen LAct (⌜ψ⌝ : M) = (formulaLenMeta (ψ : Semiproposition LAct 1) : M) := by
      have habs := DefinedFunction.shigmaOne_absolute_func M
        (formulaLen.defined (V := ℕ) (L := LAct))
        (formulaLen.defined (V := M) (L := LAct)) ![(⌜ψ⌝ : ℕ)]
      have e : (Nat.cast ∘ ![(⌜ψ⌝ : ℕ)] : Fin 1 → M) = ![(⌜ψ⌝ : M)] := by
        funext i; fin_cases i
        exact Sentence.coe_quote_eq_quote ψ
      rw [e] at habs
      have hnat := formulaLen_quote_semisentence ψ
      simpa [hnat] using habs.symm
    rw [hflen] at hQD
    have hQD' : LenBoxUnbounded TAct
        ((N₅ : M) + ((b₂ ψ : ℕ) : M) * (termLen LAct (binNumeral k) + 1))
        (instB (⌜ψ⌝ : M) k) := by
      have hle := qd_overhead_le (N₅ : M) (formulaLenMeta (ψ : Semiproposition LAct 1) : M)
        (termLen LAct (binNumeral k))
      have hb₂ : ((b₂ ψ : ℕ) : M) = 8 * (formulaLenMeta (ψ : Semiproposition LAct 1) : M) + 8 := by
        unfold b₂; push_cast; rfl
      rw [hb₂]
      exact lenBoxUnbounded_mono_V hle hQD
    -- 4. Totality of gG in M gives witness v with gG(v, k)
    have htot1 : S.toStruc ⊧ Semiformula.lMap emb (totalSent gG) :=
      Semantics.consequence_iff.mp (Theory.Proof.sound hg.1) hT
    have htot2 : (Structure.lMap emb S).toStruc ⊧ totalSent gG :=
      (Semiformula.models_lMap (s₂ := S) (Φ := emb) (σ := totalSent gG)).mp htot1
    rw [hS] at htot2
    have htot3 : ∀ x : M, ∃ v : M, gG.val.Evalb (M := M) ![v, x] := by
      simpa [models_iff, totalSent] using htot2
    obtain ⟨v, hv⟩ := htot3 k
    -- 5. Certificate (C2') in M gives N₅ + b₂(ψ)·(|binNumeral k| + 1) ≤ v
    have hc1 : S.toStruc ⊧ Semiformula.lMap emb (certC2 gG N₅ (b₂ ψ) K₂) :=
      Semantics.consequence_iff.mp (Theory.Proof.sound hC2) hT
    have hc2 : (Structure.lMap emb S).toStruc ⊧ certC2 gG N₅ (b₂ ψ) K₂ :=
      (Semiformula.models_lMap (s₂ := S) (Φ := emb) (σ := certC2 gG N₅ (b₂ ψ) K₂)).mp hc1
    rw [hS] at hc2
    have hbound : (N₅ : M) + ((b₂ ψ : ℕ) : M) * (termLen LAct (binNumeral k) + 1) ≤ v := by
      simp [models_iff, certC2, numeral_eq_natCast] at hc2
      exact hc2 k hK₂ v hv
    -- 6. Monotonicity + BoxAt semantics + (H)
    have hBoxV : LenBoxUnbounded TAct v (instB (⌜ψ⌝ : M) k) :=
      lenBoxUnbounded_mono_V hbound hQD'
    have hBoxAt : Semiformula.Eval (s := S) ![k] Empty.elim (BoxAt gG ψ) :=
      (m1h4_eval_BoxAt_exists gG ψ S hS k).mpr ⟨v, hv, hBoxV⟩
    have hHS : S.toStruc ⊧ hSent p fG gG :=
      Semantics.consequence_iff.mp (Theory.Proof.sound hH.provable) hT
    have hHk : Semiformula.Eval (s := S) ![k] Empty.elim (BoxAt gG ψ) →
        Semiformula.Eval (s := S) ![k] Empty.elim p := by
      have hH0 : Semiformula.Eval (s := S) ![] Empty.elim (∀¹ (BoxAt gG ψ 🡒 p)) := hHS
      simp at hH0
      exact hH0 k
    exact hHk hBoxAt
  exact TAct_complete_of_readings _ fun M _ _ ↦
    ⟨hS_step M (stdReading M) stdReading_lMap_emb (m1h4_stdReading_models_TAct M),
     hS_step M (swappedReading M) swappedReading_lMap_emb (m1h4_swappedReading_models_TAct M)⟩

-- ===== M1 HELPER REGION BEGIN 6 (v6.2 gate G1A hole h6: see ACCEPTANCE v4 section 4) =====
-- ===== M1 HELPER REGION END 6 =====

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
  have hψ : TAct ⊢ ∀¹ psiM p fG := m1_reflection p fG gG hf hg N_H hH N₁ hN₁ K₁ L₁ hC1
  obtain ⟨N₅', hN₅'⟩ := lenBoxUnbounded_of_proof (∀¹ psiM p fG) hψ
  exact ⟨⟨N₅', hN₅', fun K₂ hC2 ↦ m1_guard p fG gG hg N_H hH N₅' hN₅' K₂ hC2⟩,
    fun N₅ hN₅ K₂ hC2 ↦ m1_guard p fG gG hg N_H hH N₅ hN₅ K₂ hC2⟩

end M1Draft
end ArithS

/- ===== v6 APPENDIX (route (iii)). `M1Prop` must stay byte-identical to the Challenge appendix. ===== -/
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

/-- Route (iii) target. The type is the bare constant `M1Prop`; M1Check.lean tests exactly that. The term
needs no new proof: it packages the five declarations above. UNTESTED SYNTAX (`delta` on a Prop `def`; v6.1: `delta` replaces v6 `unfold`, Jon review l.134). -/
theorem m1 : M1Prop := by
  delta M1Prop
  exact ⟨BoxAt_gGraph, fun _ _ h => TActLen.provable h, m1_reflection, m1_guard, m1_bounded_payor⟩

end M1Draft
end ArithS

/- ===== v6.1 APPENDIX (B5 option (b)). `M1PropV` must stay byte-identical to the Challenge. ===== -/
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

/-- Route (iii) target, universe-polymorphic. Packages the two V-generic declarations. Fixed skeleton text:
not a proof hole. UNTESTED SYNTAX. -/
theorem m1V.{u} : M1PropV.{u} := by
  delta M1PropV
  exact ⟨@eval_BoxAt_iff, @qd_overhead_le⟩

end M1Draft
end ArithS
