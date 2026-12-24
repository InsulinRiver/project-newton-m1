# Third-Party Dependencies & Attribution

All versions and commits below are frozen and pinned for exact reproducibility.

| Component | Source / Commit | License | Bundled Here? |
|---|---|---|---|
| Lean 4 | `leanprover/lean4:v4.33.1` (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) | Apache-2.0 | No (fetched via `elan`) |
| Mathlib4 | `0df444a360eaa60ab8c11dca51a86af692955474` | Apache-2.0 | No (fetched via `lake`) |
| FormalizedFormalLogic / Foundation | `58c76ac8b26cfda45d0d5430511750489d39b25a` | Apache-2.0 | No (fetched via `lake`) |
| `lean4export` | `15f6055e299ad5b89345e533cc2192f4cc00f659` (v3.1.0 NDJSON) | Apache-2.0 | No (fetched via `git`) |
| `nanoda_lib` (`nanoda_bin`) | `0da9f98` | Apache-2.0 | No (built from source / pinned binary) |
| `lean4checker` | `v4.33.1` (`819816b2`) | Apache-2.0 | No |
| `ColombanD/open-source-game-theory` (`route-b`) | branch `colomban-route-b`, commit `3f994641ad0d28728ea0a282631c1a09abbc765a` (59 pinned files) | **NO LICENSE (all rights reserved)** | **No — see `LICENSE_AND_ATTRIBUTION.md`** |

## Upstream Attribution

This formalization builds directly on the arithmetized action theory `TAct`, length-bounded provability predicate `LenBoxUnbounded`, quotation/diagonalization (`QD`), and cut-length machinery of Colomban Duclaux et al. (`ColombanD/open-source-game-theory`, `colomban-route-b`, commit `3f994641`), which in turn builds on FormalizedFormalLogic's `Foundation` library (`58c76ac8`) and `Mathlib4` (`0df444a3`).
