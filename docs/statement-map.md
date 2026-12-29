# Statement map

The compared theorem is `LpChristoffel.exists_not_dilates`. Notation: `a = 2 - p`, `h = (1 - τ + τ s)^(1/2)`,
`s = |x'|²/|x|²` with `x = (x', x'')` in `ℝ² × ℝⁿ⁻²`.

| Mathematical step | Lean | Status |
|---|---|---|
| Support function of an origin-symmetric body with smooth boundary and positive curvature | `IsSmoothSupport` | definition |
| Two such functions with the same data `H^(1-p) Δ H` on the sphere, not multiples of each other (`n ≥ 3`, `0 ≤ p < 1`) | `exists_not_dilates` | proved |
| Laplacian and convexity of `‖x‖ f(s)` in terms of `f`, `f'`, `f''` | `hom_laplacian`, `hom_convex` | proved |
| If `w` solves the linearized equation at `h`, then `h (1 ± ε w)^(2/a)` have the same data | `exists_pair_of_kernel` | proved |
| A parameter `τ` and a smooth nonconstant solution `w` of the linearized equation exist | `exists_critical`, `exists_kernel` | proved |
| A function as in `IsSmoothSupport` is the support function of such a convex body | none | standard, not formalized |
| Invariance of the two functions under `O(2) × O(n-2)` | none | not stated in the theorem |
| Orders `j ≥ 2`, negative `p` | none | not formalized |
| Uniqueness for data close to a constant | none | not formalized |
