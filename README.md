# agda-fermat

Fermat's Last Theorem for the exponents 4 and 5, checked in Agda with
`--safe --without-K`. The proofs are constructive: no classical logic, no
postulates.

| Module | Result |
|---|---|
| `NumberTheory.FermatFour` | `x⁴ + y⁴ ≠ z²` and `x^(4(k+1)) + y^(4(k+1)) ≠ z^(4(k+1))` for nonzero integers; descent on primitive Pythagorean triples |
| `NumberTheory.FermatFive` | `x⁵ + y⁵ ≠ z⁵` and `x^(5(k+1)) + y^(5(k+1)) ≠ z^(5(k+1))` for nonzero integers; descent in ℤ[φ] |
| `NumberTheory.FermatFiveReduction` | reduction to coprime solutions with 5 ∣ z, from fifth powers modulo 25 |
| `NumberTheory.GoldenFifthPower`, `GoldenFifthPowerIdentities`, `GoldenDescent`, `GoldenDescentLemmas`, `FirstAdmissibleIdentities` | fifth roots, admissible elements and the descent step in ℤ[φ] |

`docs/THEOREM-INDEX.md` has the statement of each module.

## Dependencies

The standard library 2.4,
[agda-linear-algebra](https://github.com/verify-right/agda-linear-algebra)
(`Algebra.CoprimePower`, `Algebra.Golden*`, `NumberTheory.PowerDivides`,
`NumberTheory.CoprimeSquare`, `NumberTheory.PythagoreanTriple`, the Gaussian
and Eisenstein Euclidean domains) and
[agda-polynomial-algebra](https://github.com/verify-right/agda-polynomial-algebra)
(`Ring.QuadraticOrder`, `Algebra.EuclideanGCD`). Revisions are pinned in
`.github/workflows/agda.yml`.

The polynomial analogue (`Algebra.Polynomial.Fermat`) and the abc theorem for
polynomials are in agda-polynomial-algebra.

## Scala property tests

`examples/scala` has property tests of the identities in the descent for
exponent 5 (`sbt test`). They are tests, not proofs.

## Checking

    find src -name '*.agda' -print0 | xargs -0 -n1 agda --safe --without-K

Apache 2.0, see `LICENSE`.
