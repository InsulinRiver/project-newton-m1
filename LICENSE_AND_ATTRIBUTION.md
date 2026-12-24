# License & Attribution Summary (Clean-Room Resolution)

> **Release status:** Strictly local clean-room release package. **Do NOT push, publish, or distribute publicly** until Ben Jensen gives explicit final approval for public publication.

## 1. Clean-Room Resolution (2026-12-24)

In the initial red-team audit (`M1_ATTRIBUTION_AND_NOVELTY_AUDIT.md`, 2026-12-23), two licensing issues were identified before any public release:
1. Upstream `ColombanD/open-source-game-theory` (`colomban-route-b`, commit `3f994641ad0d28728ea0a282631c1a09abbc765a`) currently has no license file (all rights reserved under default copyright).
2. Lines 158–191 of the initial `lean/M1Solution.lean` adapted four helper lemmas from upstream `ArithS/Assembly/Family.lean:240–266`.

Both issues are resolved in this clean-room release package:
- **Zero redistributed upstream `route-b` files:** No file from `ColombanD/open-source-game-theory` is included or redistributed in this package. Upstream commit `3f994641ad0d28728ea0a282631c1a09abbc765a` is cited and pinned by commit hash and SHA-256 reference only so independent reproducers can fetch it directly from upstream.
- **Clean-room rewrite of `lean/M1Solution.lean`:** The four adapted lemmas in lines 157–191 were removed and replaced with two independent clean-room theorems (`m1h4_stdReading_models_TAct`, `m1h4_swappedReading_models_TAct`) written from scratch without copying upstream proof terms or docstrings, and re-verified end-to-end under both Lean `4.33.1` (`M1Check.lean`: `M1CHECK PASS`) and `nanoda_bin-0da9f98` (`Checked 16456 declarations with no errors`).
- **100% Project Newton authorship:** Every file in this package is authored solely by Project Newton.

## 2. Direct Dependencies (All Apache-2.0, Not Bundled)

All other direct dependencies used to build and verify this package are verified **Apache-2.0** (see `THIRD_PARTY_NOTICES.md` for exact commits):
- Lean `4.33.1` (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) — Apache-2.0
- Mathlib4 (`0df444a360eaa60ab8c11dca51a86af692955474`) — Apache-2.0
- FormalizedFormalLogic / Foundation (`58c76ac8b26cfda45d0d5430511750489d39b25a`) — Apache-2.0
- `lean4export` (`15f6055e299ad5b89345e533cc2192f4cc00f659`) — Apache-2.0
- `nanoda_lib` / `nanoda_bin` (`0da9f98`) — Apache-2.0
- `lean4checker` (`819816b2`) — Apache-2.0

## 3. Upstream Academic Attribution

This formalization builds on the arithmetized action theory `TAct`, length-bounded provability predicate `LenBoxUnbounded`, quotation/diagonalization (`QD`), and cut-length machinery of Colomban Duclaux et al. (`ColombanD/open-source-game-theory`, branch `colomban-route-b`, commit `3f994641ad0d28728ea0a282631c1a09abbc765a`), as well as FormalizedFormalLogic's `Foundation` library and `Mathlib4`.
