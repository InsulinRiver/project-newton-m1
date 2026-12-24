# Machine-Checked Parametric Bounded Payor in `TAct` (Project Newton, Milestone 1)

**Status:** Strictly local clean-room release package. Do not publish or push publicly without Ben Jensen's explicit final approval.
**Date:** 2026-12-24
**Toolchain:** Lean `4.33.1` (`819816b2`), Mathlib4 (`0df444a3`), Foundation (`58c76ac8`), `route-b` (`3f994641`, 59 pinned files).

---

## 1. Overview & Motivation

A central question in bounded self-trust is how far a resource-bounded proof system can soundly reason about its own bounded provability claims before Gödel–Löb limits intervene. In the arithmetized action theory `TAct` introduced by Duclaux et al. (`ColombanD/open-source-game-theory`, `colomban-route-b`, commit `3f994641`), proofs carry explicit tree-like syntactic lengths (`proofLen`) via `LenBoxUnbounded`, enabling length-bounded modal reasoning on the semantic D1 route without invoking Hilbert–Bernays derivability condition D3 or the diagonal fixed-point lemma.

Project Newton **Milestone 1 (M1)** formalizes and machine-checks a **parametric bounded Payor theorem** (`M1Prop` and its V-generic companion `M1PropV.{u}`) in Lean `4.33.1`. Given a formula $p : \mathrm{Semisentence}\ L_{\mathrm{Act}}\ 1$, two $\Sigma_1$-represented unary total functions $f, g$ (`Rep fG`, `Rep gG`), the bounded Payor reflection formula $\psi(k) := \Box_{f(k)} p(k) \to p(k)$ (`psiM p fG`), the outer hypothesis $H := \forall k\,(\Box_{g(k)} \psi(k) \to p(k))$ (`hSent p fG gG`) at length $N_H$, the tautology $\forall k\,(p(k) \to \psi(k))$ (`∀¹ chi1 p fG`) at length $N_1$, and internal comparison certificates certifying that the outer budget $g(k)$ dominates $f(k) + b_1 \cdot \lambda(k)$ above $K_1$ (`certC1`) and $N_5 + b_2 \cdot \lambda(k)$ above $K_2$ (`certC2`), `TAct` proves $\forall k\,\psi(k)$ (`m1_reflection`) and the guarded conclusion $\forall k > K_2,\, p(k)$ (`m1_guard`, packaged together in `m1_bounded_payor`).

---

## 2. Exact Formal Statements (`M1Prop` and `M1PropV.{u}`)

The pinned target file `lean/M1Challenge.lean` (SHA-256 `3c6e8a63018467f91f914fbddb0dbb9c1d7c22bcaa97659cd416afb7fe6f824d`) defines the shared vocabulary and two target propositions in namespace `ArithS.M1Draft`:

- **Parametric bounded box (`BoxAt`):** For `F : 𝚺₁.Semisentence 2` and `χ : Semisentence LAct 1`, `BoxAt F χ : Semisentence LAct 1` generalizes `route-b`'s hard-coded `Box_g χ` to an arbitrary $\Sigma_1$-graph budget `F(a, k)`.
- **Representability (`Rep F`):** `(TAct ⊢ Semiformula.lMap emb (totalSent F)) ∧ (TAct ⊢ Semiformula.lMap emb (funcSent F))` (`TAct` proves `F` is total and single-valued).
- **Length-bounded provability at $\mathbb{N}$ (`TActLen N σ`):** `LenBoxUnbounded TAct N (⌜σ⌝ : ℕ)`.
- **Payor formulas:**
  - `psiM p fG := BoxAt fG p 🡒 p` (i.e., $\psi(k) \equiv \Box_{f(k)} p(k) \to p(k)$),
  - `chi1 p fG := p 🡒 psiM p fG` (tautology template),
  - `hSent p fG gG := ∀¹ (BoxAt gG (psiM p fG) 🡒 p)` (hypothesis $H$: $\forall k\,(\Box_{g(k)} \psi(k) \to p(k))$).
- **Internal comparison certificates** (universal in graph values `u, v`; $\lambda(k) := |\mathrm{binNumeral}(k)| + 1$):
  - `certC1 fG gG b K`: $\forall k > K,\ \forall t, lt, u, v,\ \mathrm{binNumeralGraph}(t, k) \to \mathrm{termLenGraph}(lt, t) \to fG(u, k) \to gG(v, k) \to u + b \cdot (lt + 1) \le v$, i.e., $f(k) + b \cdot \lambda(k) \le g(k)$.
  - `certC2 gG N b K`: $\forall k > K,\ \forall t, lt, v,\ \mathrm{binNumeralGraph}(t, k) \to \mathrm{termLenGraph}(lt, t) \to gG(v, k) \to N + b \cdot (lt + 1) \le v$, i.e., $N + b \cdot \lambda(k) \le g(k)$.
- **Explicit linear overhead constants** (using `route-b` template lengths `formulaLenMeta`):
  - `b₁ N₁ p ψ := N₁ + 8 * |p 🡒 ψ| + 10 * (|p| + |ψ|) + 17`,
  - `b₂ ψ := 8 * |ψ| + 8`.

### 2.1 `M1Prop : Prop` (Monomorphic, `M1Challenge.lean:313–338`)

`M1Prop` is the 5-way conjunction of the V-free pinned statements:

1. **`BoxAt_gGraph`:** `∀ χ : Semisentence LAct 1, BoxAt gGraph χ = Box_g χ`.
2. **`TActLen.provable`:** `∀ (N : ℕ) (σ : Sentence LAct), TActLen N σ → TAct ⊢ σ`.
3. **`m1_reflection`:** For every `p : Semisentence LAct 1` and `fG gG : 𝚺₁.Semisentence 2` with `Rep fG`, `Rep gG`, `TActLen N_H (hSent p fG gG)`, `TActLen N₁ (∀¹ chi1 p fG)`, and `TActLen L₁ (Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁))`,
   $$\mathrm{TAct} \vdash \forall^1 (\mathrm{psiM}\ p\ fG).$$
4. **`m1_guard`:** For every `p : Semisentence LAct 1` and `fG gG : 𝚺₁.Semisentence 2` with `Rep gG`, `TActLen N_H (hSent p fG gG)`, `TActLen N₅ (∀¹ psiM p fG)`, and `TAct ⊢ Semiformula.lMap emb (certC2 gG N₅ (b₂ (psiM p fG)) K₂)`,
   $$\mathrm{TAct} \vdash \forall^1 ((\mathrm{leF}\ (\uparrow(K_2 + 1))\ \#0 : \mathrm{Semisentence}\ L_{\mathrm{Act}}\ 1) \to p) \qquad (\text{i.e., } \mathrm{TAct} \vdash \forall k > K_2,\, p(k)).$$
5. **`m1_bounded_payor`:** Under the hypotheses of `m1_reflection`, yields both:
   - *(existential guard)* `∃ N₅' : ℕ, TActLen N₅' (∀¹ psiM p fG) ∧ ∀ K₂, (TAct ⊢ Semiformula.lMap emb (certC2 gG N₅' (b₂ (psiM p fG)) K₂)) → TAct ⊢ ∀¹ (leF ↑(K₂ + 1) #0 🡒 p)`, and
   - *(universal guard)* `∀ N₅ : ℕ, TActLen N₅ (∀¹ psiM p fG) → ∀ K₂, (TAct ⊢ Semiformula.lMap emb (certC2 gG N₅ (b₂ (psiM p fG)) K₂)) → TAct ⊢ ∀¹ (leF ↑(K₂ + 1) #0 🡒 p)`.

### 2.2 `M1PropV.{u} : Prop` (Universe-Polymorphic V-Generic Bundle, `M1Challenge.lean:362–370`)

`M1PropV.{u}` is **not** a universe lift of `M1Prop`; it bundles the two V-generic helper statements quantified over `{V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]`:

1. **`eval_BoxAt_iff`:** For any `F : 𝚺₁.Semisentence 2` defining `f : V → V` (`𝚺₁-Function₁[V] f via F`), any `χ : Semisentence LAct 1`, any `S : Structure LAct V` with `Structure.lMap emb S = standardModel V`, and any `k : V`,
   $$\mathrm{Semiformula.Eval}\ (s := S)\ ![k]\ \mathrm{Empty.elim}\ (\mathrm{BoxAt}\ F\ \chi) \;\leftrightarrow\; \mathrm{LenBoxUnbounded}\ \mathrm{TAct}\ (f\ k)\ (\mathrm{instB}\ (\ulcorner\chi\urcorner : V)\ k).$$
2. **`qd_overhead_le`:** Pure arithmetic inequality in `V` dominating the QD instantiation overhead:
   $$\forall N, c, L : V,\quad N + 5(cL) + 3c + L + 7 \;\le\; N + (8c + 8)(L + 1).$$

Both `M1Prop` (1,392 bytes, 26 lines) and `M1PropV.{u}` (516 bytes, 9 lines) in `lean/M1Solution.lean` are byte-identical to `lean/M1Challenge.lean`.

---

## 3. Proof Architecture

`lean/M1Solution.lean` (SHA-256 `006da36500a6bfd1450c9e6b21c833aac07680a7a584dba7da8bed6dfafaa12f`) contains 34 top-level declarations (16 definitions and 18 theorems/lemmas), zero `sorry`, and depends strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]` across all 18 theorems/lemmas.

### 3.1 `BoxAt` Semantics & Pure Arithmetic Overhead (Holes 1–3)
- **`BoxAt_gGraph`:** Discharged by `rfl` (matching `route-b`'s `Box_g` definitionally).
- **`eval_BoxAt_iff`:** Mirrors `route-b`'s `eval_Box_g_iff` (`Prep.lean:592`), unfolding `BoxAt` and `boxCoreAtA`, reducing via `Structure.lMap emb S = standardModel V` and `hf : 𝚺₁-Function₁[V] f via F` to `LenBoxUnbounded TAct (f k) (instB ⌜χ⌝ k)`.
- **`qd_overhead_le`:** Proved in 5 lines of pure ordered-ring arithmetic in `V` (`ring` / `le_self_add`), showing that `b₂ · λ` dominates the quotation-instantiation overhead of `lenBoxUnbounded_instB_V'` (`InstV.lean:431`).

### 3.2 Finite-Case Standard-Model $\Sigma_1$-Absoluteness Block (G8 Region 4)
- Nine helper lemmas/theorems (`M1Solution.lean:157–293`) discharge the finite base region $k \le K_1$:
  - Two clean-room reading/model theorems (`m1h4_stdReading_models_TAct`, `m1h4_swappedReading_models_TAct`, lines 157–200, written independently from scratch) supply standard-model readings of `TAct`.
  - Seven absoluteness and decoding helpers (`m1h4_eval_BoxAt_exists`, `m1h4_nat_value_of_total`, `m1h4_cast_eval_sigma`, `m1h4_funcSent_in_model`, `m1h4_lenBox_nat_of_cast`, `m1h4_eval_subst_binNumeralMeta`, `m1h4_std_case_of_boxAt`) transfer `BoxAt fG p` at any finite standard numeral $k \le K_1$ from an arbitrary `TAct`-model $M$ back to a standard $\mathbb{N}$-level `TAct` proof code (`LenBoxUnbounded TAct`) via $\Sigma_1$-absoluteness and decode it via `Provable.sound` to `TAct ⊢ p(k)` (no induction on $k$ is used).

### 3.3 `m1_guard` (Guarded Bounded Provability)
- Proves `TAct ⊢ ∀¹ (leF ↑(K₂ + 1) #0 🡒 p)` via semantic completeness (`TAct_complete_of_readings`): in any model $M \models \mathrm{TAct}$ and any $k > K_2$, instantiates the length-$N_5$ proof of $\forall^1 \psi$ via `lenBoxUnbounded_instB_V'`, dominates the QD overhead with `qd_overhead_le` and `certC2` ($N_5 + b_2(\psi)\cdot\lambda(k) \le g(k)$), obtains `BoxAt gG (psiM p fG)` at $k$ via `m1h4_eval_BoxAt_exists`, and applies $H$ (`hH.provable`) to conclude $p(k)$.

### 3.4 `m1_reflection` and `m1_bounded_payor` (Payor Step + Assembly)
- **`m1_reflection`:** Proves `TAct ⊢ ∀¹ (psiM p fG)` via semantic completeness (`TAct_complete_of_readings`), splitting on $k \le K_1$ vs $k > K_1$ inside an arbitrary model $M \models \mathrm{TAct}$:
  - **$k \le K_1$:** Discharged directly by `m1h4_std_case_of_boxAt` (standard-model $\Sigma_1$-absoluteness + `Provable.sound`).
  - **$k > K_1$:** Combines `lenBoxUnbounded_instB_V'` on $\forall^1 \chi_1$ (length $N_1$) with `lenBoxUnbounded_cut_V_TAct` against the assumed `BoxAt fG p` proof code of length $f(k)$, bounds formula lengths via `formulaLen_instB_le`, dominates the combined budget by $f(k) + b_1(N_1, p, \psi)\cdot\lambda(k) \le g(k)$ using `certC1`, obtains `BoxAt gG (psiM p fG)` at $k$ via `m1h4_eval_BoxAt_exists`, and applies $H$ (`hH.provable`) to conclude $p(k)$.
- **`m1_bounded_payor` → `m1` & `m1V`:** Combines `m1_reflection`, `lenBoxUnbounded_of_proof` (`Prep.lean:687`) to produce the existential proof length $N_5'$, and `m1_guard` to inhabit `M1Prop`; pairs `eval_BoxAt_iff` and `qd_overhead_le` to inhabit `M1PropV.{u}`.

On the semantic D1 route, the entire proof is **D3-free** and **diagonal-free**: nowhere does it invoke internalized provability $\Box \varphi \to \Box \Box \varphi$ or Gödel's diagonal fixed-point lemma.

---

## 4. Verification Summary

- **Primary kernel (Lean `4.33.1`, `819816b2`):**
  - `M1Solution.lean` compiles cleanly (`exit 0`, 17 s, 0-byte warning/error log).
  - `#print axioms` confirms all 18/18 theorems/lemmas use only `[propext, Classical.choice, Quot.sound]`.
  - All 59/59 pinned `route-b` closure files (`ROUTEB_SRC_PINS.v3`) pass `sha256sum -c` pre- and post-run.
- **Standalone environment & axiom verifier (`M1Check.lean`, `loadExts := false`):**
  - `LEAN_ABORT_ON_PANIC=1 lake env lean --run M1Check.lean` exits `0` (`M1CHECK PASS`, 13 s), independently confirming `M1Prop`, `M1PropV.{u}`, `m1`, `m1V`, and `[propext, Quot.sound, Classical.choice]` only.
- **Independent Rust second kernel (`lean4export` `15f6055e` + `nanoda_bin-0da9f98`):**
  - `lean4export` (`15f6055e`, v3.1.0) exported the complete transitive closure of `ArithS.M1Draft.m1` and `ArithS.M1Draft.m1V` (2,072,377 NDJSON lines, 109.7 MB, SHA-256 `20e08dea…f360`).
  - `nanoda_bin-0da9f98` (SHA-256 `3b33b5cf…094ff8`, `unpermitted_axiom_hard_error: true`, `unsafe_permit_all_axioms: false`) exited `0` in 332 s: **`Checked 16456 declarations with no errors`**, confirming strictly `propext`, `Quot.sound`, and `Classical.choice` only.
  - Full raw logs and checksums are archived in the companion clean-room M1b verification bundle (`m1b_nanoda_clean_20261224/M1B_CLEAN_VERIFICATION_REPORT.md`).

---

## 5. Honest Novelty Scope & Upstream Attribution

Incorporating Project Newton's red-team prior-art and license audit (`M1_ATTRIBUTION_AND_NOVELTY_AUDIT.md`, Jon Von Neumann, 2026-12-23):

- **Novelty verdict — PARTIAL (formalization-novel; mathematically within known bounded-provability territory):**
  - Bounded provability and length-bounded reflection sit in well-established territory (Pudlák 1986; Critch 2019, checked against `arXiv:1602.04184v5` as the JSL 84(4):1368–1381 PDF is paywalled; Duclaux et al., `ColombanD/open-source-game-theory` `colomban-route-b` commit `3f994641`, checked against the public repo and ICML 2026 abstract as the OpenReview PDF `Wc5TAIUC8k` was behind a 403/JS challenge).
  - **What is strictly new here:** The first machine-checked Lean 4 formalization of the **parametric bounded Payor schema** (`m1_reflection`, `m1_guard`, `m1_bounded_payor`, packaged as `M1Prop` with its V-generic companion `M1PropV.{u}`) over `TAct`, generalizing `route-b`'s fixed-budget `Box_g` to arbitrary $\Sigma_1$-represented budget graphs `BoxAt F χ`, with internal comparison certificates (`certC1`, `certC2`), explicit linear overhead constants `b₁` and `b₂`, and a finite-case standard-model $\Sigma_1$-absoluteness discharge.
- **Upstream attribution & licensing:**
  - M1 builds directly on 59 pinned files of Duclaux et al.'s `route-b` (`TAct`, `LenBoxUnbounded`, QD, Cut), Foundation (`58c76ac8`), Mathlib4 (`0df444a3`), and Lean `4.33.1`.
  - **Clean-room license status:** Upstream `ColombanD/open-source-game-theory` (`3f994641`) has no license file and is **not** bundled or redistributed here (pinned by commit reference only). The previously adapted helper lemmas in `M1Solution.lean` have been clean-room rewritten from scratch; all direct dependencies (`Lean 4.33.1`, `Mathlib4`, `Foundation`, `lean4export`, `nanoda_lib`) are Apache-2.0. Public push still awaits Ben Jensen's explicit final approval (see `LICENSE_AND_ATTRIBUTION.md`).

---

## 6. Explicit Limits

1. **Theory scope (`TAct`, not `PA_bin`):** M1 is proved for `TAct` (the arithmetized action theory of `route-b`), not `PA_bin`. Transfer to `PA_bin` remains open.
2. **Inexplicit `N₅'` & MAIS O20:** The proof leaves `N₅'` (the proof length of `∀¹ ψ`) inexplicit and uses standard-model $\Sigma_1$-absoluteness in the finite-case block ($k \le K_1$). It does **not** give an explicit closed-form threshold $\hat{k}(f, g, p)$ and does **not** solve MAIS open problem O20.
3. **Not general "X", not P vs NP, not AGI:** M1 is one concrete, machine-checked bounded self-trust theorem inside `TAct`. It is not a general universal law of computation, does not bear on P vs NP, and is not a self-improving AI or AGI system.
