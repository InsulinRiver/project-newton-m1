# Project Newton — Milestone 1 (M1): Machine-Checked Parametric Bounded Payor in `TAct`

> **STATUS: STRICTLY LOCAL CLEAN-ROOM RELEASE PACKAGE — DO NOT PUBLISH OR PUSH PUBLICLY WITHOUT BEN JENSEN'S EXPLICIT FINAL OK.**
> Every file in this package is authored solely by Project Newton. Zero files from upstream `ColombanD/open-source-game-theory` (`colomban-route-b`, commit `3f994641ad0d28728ea0a282631c1a09abbc765a`) are bundled; upstream is pinned by commit reference only for independent reproducers. See [`LICENSE_AND_ATTRIBUTION.md`](LICENSE_AND_ATTRIBUTION.md).

## What This Repository Contains

A self-contained, machine-checked Lean `4.33.1` formalization of **Milestone 1 (`M1Prop` and `M1PropV.{u}`)** — a parametric bounded Payor theorem over the arithmetized action theory `TAct` of Duclaux et al. (`route-b`), with:

- **Zero `sorry`**, **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only across all 18 theorems/lemmas of 34 top-level declarations).
- **D3-free and diagonal-free proof on the semantic D1 route** (`TAct_complete_of_readings`).
- **Explicit linear overhead constants** `b₁(N₁, p, ψ)` and `b₂(ψ)` and a finite-case standard-model $\Sigma_1$-absoluteness discharge (`k ≤ K₁`).
- **Independent dual-kernel verification:** `M1Check.lean` (`loadExts := false`, `M1CHECK PASS`) and `lean4export` (`15f6055e`) + `nanoda_bin-0da9f98` (`Checked 16456 declarations with no errors`).

## Layout

- `TECHNICAL_NOTE.md` — Technical note stating the exact formal theorems (`M1Prop`, `M1PropV.{u}`), proof structure, honest novelty scope, upstream attribution, and limits.
- `LICENSE_AND_ATTRIBUTION.md` — Clean-room license resolution, zero-redistribution policy for `route-b`, Apache-2.0 dependency summary, and academic attribution.
- `THIRD_PARTY_NOTICES.md` — Exact pinned commits and licenses for all upstream dependencies.
- `reproduce.sh` — One-command local reproduction script (`lean -o` + `#print axioms` + `M1Check.lean` + optional `lean4export` + `nanoda_bin`).
- `lean/M1Challenge.lean` — Pinned formal target (`M1Prop`, `M1PropV.{u}`).
- `lean/M1Solution.lean` — Clean-room complete proof (`m1 : M1Prop`, `m1V : M1PropV.{u}`).
- `lean/M1Check.lean` — Standalone `loadExts := false` environment & axiom verifier.
- `scripts/g1a_skeleton_diff.py`, `scripts/m1check_export.py` — Optional structural verification scripts. Note two benign non-kernel script exits on `M1Solution.lean`: `m1check_export.py` passes metadata and structural checks before its static helper-name census regex stops on Lean 4.33's `simp`-generated auxiliary lemma `ArithS.M1Draft.m1h4_nat_value_of_total._simp_1_1` (itself checked inside `nanoda`'s 16,456 declarations); `g1a_skeleton_diff.py` reports F11 solely because the two `-- intended:` comment lines above `sorry` in `m1_bounded_payor` were removed when closing the hole.

## Explicit Limits

This result establishes a parametric bounded self-trust theorem inside `TAct` only. It does **not** settle MAIS open problem O20, does **not** transfer automatically to `PA_bin`, does **not** give a general universal law "X" of computation, does **not** bear on P vs NP, and does **not** build AGI or self-improving AI.
