# Nonuniqueness for the even L_p Christoffel problem, 0 ≤ p < 1

A Lean 4 proof that, for every `n ≥ 3` and `0 ≤ p < 1`, two origin-symmetric smooth convex bodies in `ℝⁿ` with positive
curvature can have the same `L_p` Christoffel data without being dilates of each other.

## Result

`LpChristoffel.exists_not_dilates`. Let `n ≥ 3` and `0 ≤ p < 1`. There are functions `H₁`, `H₂` on `ℝⁿ` with

- `H (r x) = |r| H x` for all real `r`, and `H x > 0` for `x ≠ 0`,
- `H` is `C^∞` away from the origin,
- the second derivative of `H` at a unit vector `u` is positive definite on the hyperplane orthogonal to `u`,

such that `H₁^(1-p) Δ H₁ = H₂^(1-p) Δ H₂` on the unit sphere, and `H₂` is not a real multiple of `H₁`.

A function with these three properties is the support function of an origin-symmetric convex body with smooth boundary and
positive curvature. On the unit sphere `Δ H` is the sum of the principal radii of curvature. The statement is about support
functions; the passage from `H` to the convex body is standard and is not formalized here.

## What is not proved

- Nothing is claimed for other values of `p`, for `n = 2`, or for the `L_p` Christoffel–Minkowski problems of order `j ≥ 2`,
  where the Laplacian is replaced by a higher elementary symmetric function of the principal radii.
- No uniqueness statement is proved. In particular, uniqueness for data close to a constant is not part of this repository.
- The invariance of the bodies under `O(2) × O(n-2)` is used in the construction but is not part of the theorem.
- The theorem says that some data have two solutions. It does not say which data, or how many solutions there are.

## Relation to earlier work

K. Patsalos and C. Saroglou, *A note on the L_p-Brunn–Minkowski inequality for intrinsic volumes and the
L_p-Christoffel–Minkowski problem* ([doi:10.1090/tran/9713](https://doi.org/10.1090/tran/9713),
[arXiv:2411.17896](https://arxiv.org/abs/2411.17896)), Theorem 1.4, proved for orders `1 ≤ j ≤ n-2`, `0 ≤ p < 1`,
`(p, j) ≠ (0, 1)`, that even data close to a constant have exactly one even solution. They remark that they know of no results
that indicate whether this holds without the closeness assumption. The theorem proved here shows that for `j = 1` and `0 < p < 1` it does not. The case `p = 0`,
`j = 1` is included here but is outside the range of their theorem.

F. Hong, Z. Wang and S. Yin ([arXiv:2612.24574](https://arxiv.org/abs/2612.24574)) constructed two solutions of a Hessian quotient equation
on `S³` by a symmetric perturbation of a background with a kernel, and found the background by a similar shooting argument.

M. N. Ivaki ([capillary-lp-christoffel-minkowski](https://github.com/mohammadivaki/capillary-lp-christoffel-minkowski)) formalized
existence and uniqueness for a capillary version of the `L_p` Christoffel–Minkowski problem in Lean. That is a different
statement, and no code from it is used here.

A limited search in December 2026 (arXiv, OpenAlex, Zenodo, GitHub, Palomar) found no earlier proof of this statement and no
earlier Lean formalization. This does not establish priority.

## Method

The bodies are invariant under `O(2) × O(n-2)`, so `H x = ‖x‖ f(s)` with `s = |x'|²/|x|²`, `x' ∈ ℝ²`.

- **Reduction.** The Laplacian and the convexity are expressed by `f`, `f'`, `f''`. (`Geometry.lean`)
- **Two bodies from one linear equation.** Put `a = 2 - p` and `h = (1 - τ + τ s)^(1/2)`. If `w` is a smooth solution of the
  equation linearized at `h`, then `h (1 + ε w)^(2/a)` and `h (1 - ε w)^(2/a)` have **exactly** the same data, because the
  data is even in `ε`. No implicit function theorem is needed. (`Pair.lean`)
- **Shooting from `s = 1`.** The solution regular at `s = 1` is a power series in `1 - s`, continuous in `τ`.
  (`Series.lean`, `Family.lean`)
- **Critical parameter.** The flux is nonnegative for `τ = 0`, and it changes sign for `τ = 1` because `a > 1`. For the
  largest `τ` with nonnegative flux, the flux tends to `0` at `s = 0`. (`Critical.lean`, `Threshold.lean`)
- **Regularity at `s = 0`.** The Wronskian with the solution analytic at `s = 0` vanishes, so the two solutions are
  proportional. (`Regular.lean`)

## How to check

`lake exe cache get`, then `lake build`. The only warning is the intended `sorry` in `Challenge.lean`.
`scripts/verify-comparator.sh` compares `Solution.lean` with `Challenge.lean` and replays the proof in three kernels (Linux with
`bwrap`). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lake-manifest.json`.

## Files

- `Challenge.lean`: the definition and the statement, for reading.
- `Solution.lean`: the same statement, proved from the development.
- `LpChristoffel/`: the development, using only Mathlib. `Main.lean` contains the theorem.
- `docs/statement-map.md`: which parts of the mathematical argument correspond to which Lean statements.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`; `native_decide` is not used.

## How this was produced

Author and maintainer: Yoshitsugu Kojima ([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The question and an informal argument for all orders `j` were worked out with AI systems at the request of the author. Claude
Opus 5.6 (Anthropic) found the proof for `j = 1` that is formalized here, wrote the Lean statement and proofs, and prepared
this repository. No human expert has reviewed the work,
and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
