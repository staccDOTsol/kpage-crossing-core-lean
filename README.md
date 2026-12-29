> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# kpage-crossing-core-lean

Standalone, zero-import Lean `4.37.1` formalization of the exact `k`-page crossing number formula `Z_k(n)`, its sum-formula equivalence, special cases (`k = 1`, Harary-Hill `k = 2`, Bernhart-Kainen `n <= 2k`), and all `65` entries of Table `tabvalues` from **arXiv:2612.44632v1** (Philipp Hungerlaender, *"The k-page crossing number of the complete graph"*, December 28, 2026).

- **Author / Maintainer:** Jarett Dunn (`@staccoverflow`)
- **License:** MIT
- **Dependencies:** None (zero Mathlib, zero `Std`, zero `import` statements, zero `set_option`)
- **Lean Version:** `leanprover/lean4:v4.37.1` (`-DautoImplicit=false`)
- **Hygiene:** zero `sorry`, zero `native_decide`, zero custom axioms; `table_values_exact` (`65/65` entries) uses **zero axioms** and remaining `4/5` public theorems (`5/6` total incl. private helper) use only `[propext, Classical.choice, Quot.sound]`.

## Honest Scope

This file formalizes unconditionally:

- `Z_eq_sum_formula_all_kn`: exact equivalence between closed-form `Z_k(n)` (`eq:Z`) and `(1/2) * sum_{j=1}^{n/k} (j-1)(n-1-j)(n-kj)` for all `k, n : Nat` (cleared denominator `24`).
- `Z_one_eq_choose_4`: `Z_1(n) = C(n, 4)` for all `n : Nat`.
- `Z_two_eq_harary_hill`: `Z_2(n) = H(n) = (1/4) * floor(n/2) * floor((n-1)/2) * floor((n-2)/2) * floor((n-3)/2)` for all `n : Nat`.
- `Z_eq_zero_iff_le_2k`: Bernhart-Kainen book thickness characterization `Z_k(n) = 0 <-> n <= 2*k` for all `k >= 1, n >= 4`.
- `table_values_exact`: zero-axiom verification of all `65/65` entries of Table `tabvalues` (`k = 2..6`, `n = 8..20`).

It does **not** formalize the topological lower bound `nu_k(K_n) >= Z_k(n)` or optimal-drawing classification.

## Public Theorems & Axiom Footprints

| Theorem | Axioms |
| --- | --- |
| `KPageCrossingCore.table_values_exact` | none (`0` axioms) |
| `KPageCrossingCore.Z_eq_sum_formula_all_kn` | `[propext, Classical.choice, Quot.sound]` |
| `KPageCrossingCore.Z_one_eq_choose_4` | `[propext, Classical.choice, Quot.sound]` |
| `KPageCrossingCore.Z_two_eq_harary_hill` | `[propext, Classical.choice, Quot.sound]` |
| `KPageCrossingCore.Z_eq_zero_iff_le_2k` | `[propext, Classical.choice, Quot.sound]` |

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false KPageCrossingCore.lean
shasum -a 256 -c SHA256SUMS.txt
```
