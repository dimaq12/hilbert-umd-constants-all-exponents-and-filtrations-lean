# Hilbert transform and unconditionality constants of the spaces of Lorist and van Neerven, for all exponents and for σ-finite filtrations

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/hilbert_umd_constants_all_exponents_and_filtrations.pdf` by Dmitry Serikov.

## Background

For a Banach space `E` let `ħ_{p,E}` be the norm of the Hilbert transform on `L^p(ℝ;E)` and `β_{p,E}` the unconditionality constant of
`E`-valued martingale differences. By results of Burkholder and Bourgain each of the two constants is bounded by a multiple of the square of the
other. E. Lorist and J. van Neerven (arXiv:2609.10444) proved that neither square can be replaced by a smaller power. They defined spaces `X_n` and
`Y_n` of dimension `2^n` with

    ħ_{p,X_n} ≂ n,   β_{p,X_n} ≂ √n,   β_{p,Y_n} ≂ n,   ħ_{p,Y_n} ≂ √n      (1 < p < ∞).

For `p = 2` this is Theorem 1.1 of their paper, and it is completely formalised, over both scalar fields, in their own repository
(https://github.com/elorist/UMD_Hilberttransform). For the other exponents it is their Corollary 1.3, which according to the documentation is
outside the scope of that repository.

## Relation to the formal development of Lorist and van Neerven

The following refers to revision `51cf866` (15 October 2026, version number 1.0.0, Lean 4.35.0) of their repository. For `p = 2` it already contains:

* Theorem 1.1, and a version with explicit constants, `main_theorem_p2_quantitative`;
* direct proofs of the two lower bounds of order `√n`, for `β_{2,X_n}` and `ħ_{2,Y_n}`, without the quadratic inequalities between `ħ` and `β`,
  with better constants: `√(n+1)/(4√2)` and `δ√(n+1)/√2`, `δ = (2/π) log(27/16)`, against `√n/6` in both cases;
* the equality of the unconditionality constants for dyadic martingales and for σ-finite filtrations, `umdBound_two_iff_finiteDyadicTerminalBound`.

The present repository takes over the definitions of their file `Challenge.lean`, adapted to Lean 4.36.0, and adds:

* Corollary 1.3 of their paper, for all `1 < p < ∞`, with the extrapolation theorems on which it depends;
* the equality of the two unconditionality constants for all `1 ≤ p < ∞` (`beta_eq_dyadic`); the same passage via Burkholder's zigzag-concave envelope is also formalised in Tau Ceti (https://github.com/TauCetiProject/TauCeti, revision `a6aa384`, `CubeBound.eLpNorm_scalarTransform_le_of_martingaleOnCover`) and is proved here independently for the definitions of Lorist and van Neerven;
* smaller constants in the two upper bounds of order `√n` at `p = 2`:

| | Remark 1.2 of the paper | their Lean development | here |
|---|---|---|---|
| `β_{2,X_n}`, real scalars | `176 √(n+1)` | `285 √(n+1)` | `39 √(n+1)` |
| `β_{2,X_n}`, complex scalars | `351 √(n+1)` | `448 √(n+1)` | `39 √(n+1)` |
| `ħ_{2,Y_n}` | `40 √(n+1)` | `57 √(n+1)` | `5 √(n+1)` |

  They also state the bound `n+1`, which is better than `39 √(n+1)` for `n < 1520` and better than `5 √(n+1)` for `n < 24`.

## Results

* `HilbertUMD.Comparison.theorem_1_1`: Theorem 1.1, in the form stated by Lorist and van Neerven in their file `Challenge.lean`: there are `c, C > 0` such that
  for all `n ≥ 1`, over `ℝ` and over `ℂ`, the dimensions are `2^n` and the eight inequalities hold in `L²`.
* `bounds_real`, `bounds_complex`: the same for all `n ≥ 0` with explicit constants,

      n/7 ≤ ħ_{2,X_n} ≤ n+1,        √n/6 ≤ β_{2,X_n} ≤ 39 √(n+1),
      2n/3 ≤ β_{2,Y_n} ≤ n+1,       √n/6 ≤ ħ_{2,Y_n} ≤ 5 √(n+1).

* `HilbertUMD.Comparison.corollary_1_3`: for every real `p > 1` there are `c, C > 0`, depending on `p` only, such that the eight inequalities hold in `L^p`
  for all `n ≥ 1`, over `ℝ` and over `ℂ`.
* `beta_eq_dyadic`: for every Banach space and `1 ≤ p < ∞` the unconditionality constant for σ-finite filtrations is equal to the one for dyadic martingales.
* `Extrapolation.exists_extrapolation`: for `1 < p, q < ∞` there is `c` with `ħ_{q,E} ≤ c (ħ_{p,E} + 1)` for all finite-dimensional real Banach spaces `E`.

The estimates of order `n` and `√n` are due to Lorist and van Neerven. The passage from dyadic to general martingales follows Burkholder's zigzag-concave envelope method (Hytönen–van Neerven–Veraar–Weis, Vol. I, §4.5, Theorem 4.5.6) and is independent of Tau Ceti. The proofs of the lower bound for `ħ_{2,Y_n}` and of the extrapolation also differ from those of Lorist and van Neerven. The lower bound for `β_{2,X_n}` uses the same test martingale as their Lean development.

## Definitions

The module `Statement` reproduces the definitions of the file `Challenge.lean` of the repository of Lorist and van Neerven, revision `51cf866` (Apache License
2.0; the file is not contained in the tagged release `v1`). They are adapted from Lean 4.35.0 to Lean 4.36.0; the proofs contained in the construction of the
norms have been replaced, and no proof was taken from that repository.

* The principal value is a relation: the estimate for `f ∈ C¹_c(ℝ;E)` includes the assertion that the limit exists at every point.
* The martingales are `L^p`-martingales with respect to finite filtrations on arbitrary measure spaces, the measure being σ-finite on each
  σ-algebra of the filtration; the coefficients are arbitrary scalars of modulus one. The sample spaces are taken in an arbitrary universe.
* The constants are infima in `[0,∞]` over the admissible real constants.

## Scope

Every theorem, proposition and lemma of the accompanying paper is formalised, without hypotheses taken from the literature. Remarks are not formalised. The following are not treated:

* the dependence of the constants on `p`: the constants `C` obtained for the exponent `p` tend to infinity as `p` decreases to `2`, although the constant at
  `p = 2` is finite. This is an effect of the method; a remark in the paper, which is not formalised, shows how interpolation removes it for `β`, and Tau Ceti formalises `β_p ≤ 226 p p' β_q` (Hytönen–van Neerven–Veraar–Weis, Vol. I, Theorem 4.2.7, `beta_le_mul_conjExponent`);
* equality of the constants of the real and of the complex spaces; only the inequality `real ≤ complex` is proved and used;
* the general quadratic inequalities `ħ ≤ 2β²` and `β ≤ 2ħ²`, which are quoted in the introduction of the paper and not used;
* extrapolation for the Hilbert transform to smaller exponents in infinite-dimensional spaces (finite-dimensionality is a limitation of the formalisation, not of the theorem).

## Origin of the code

* `Line.Cubic` to `Line.LowerBounds`: v1.0.0, https://doi.org/10.5281/zenodo.25545681
* `Dyadic.Cube` to `Dyadic.Separation`: v1.0.1, https://doi.org/10.5281/zenodo.25544701 (`Dyadic.Extrapolation` in a more general form)
* `Extrapolation.Maximal`: v1.0.0, https://doi.org/10.5281/zenodo.25546589, and
  https://github.com/dimaq12/local-matrix-maximal-and-kinetic-transfer-lean
* `Statement`: see above. The remaining modules are new.

## Modules

| Module | Content |
|---|---|
| `Statement` | the spaces and the two constants |
| `Zigzag`, `Filtration` | the zigzag-concave function, dyadic martingales and σ-finite filtrations |
| `Models` | the isometries between the models of the spaces |
| `Line.*` | the Hilbert transform on `L²(ℝ)`, upper bounds in `L²`, lower bound for `X_n` |
| `Line.DyadicEnergy` | the lower bound for `ħ_{2,Y_n}` |
| `Dyadic.*` | transforms of dyadic martingales in `X_n` and `Y_n`, extrapolation |
| `Dyadic.RowEnergy`, `Transference` | the lower bounds for `β`, transfer to the spaces of `Statement` |
| `HilbertConstant`, `Comparison` | the case `p = 2` |
| `Extrapolation.*` | maximal function, mean oscillations, duality, all exponents |

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`python3 scripts/declaration_inventory.py` compares, by name, the declarations of the compiled environment (listed by
`scripts/EnvironmentInventory.lean`) with `AxiomAudit.lean` and with the names annotated in the paper.

`python3 scripts/verify_hilbert_umd_constants_all_exponents_and_filtrations.py` needs numpy. It tests some of the identities and inequalities of the paper in
floating-point arithmetic and writes `scripts/hilbert_umd_constants_all_exponents_and_filtrations_verification.json`.

## License

Apache-2.0. The definitions in the module `Statement` are by Emiel Lorist and Jan van Neerven, under the same licence; the changes are listed at the top of that file.
