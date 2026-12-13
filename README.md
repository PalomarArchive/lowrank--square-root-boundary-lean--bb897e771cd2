# Learning rates for the shuffled noncommutative AM–GM inequality

Lean 4 formalization of the upper bounds on the universal learning rate in *Order-sharp step sizes for the shuffled noncommutative AM–GM inequality* by Yimin Zhong and Jiaxin Zhou, with exact results for one and two updates. The main declarations are in [Solution.lean](Solution.lean).

For $n$ Hermitian matrices $0\preceq M_i\preceq I$, set $A_i=I-\eta M_i$ and $G=n^{-1}\sum_i A_i$. Write $R_{m,n}$ for the uniform mean of the chronological products of $m$ updates sampled without replacement. The radius $\eta_*(m,n)$ is the largest guaranteed step, defined as the supremum of the $r\in[0,1]$ for which $\|R_{m,n}\|\leq\|G\|^m$ holds for every $\eta\in[0,r]$, in every dimension, for every such family. All norms are Euclidean operator norms. The independent-sampling mean is exactly $G^m$.

## Verified results

| Declaration in the Palomar challenge | Mathematical statement |
| --- | --- |
| `short_pass_radius` | $\eta_*(m,n)=1$ for $m=1,2$ and $m\leq n$. |
| `simplex_counterexample` | For $3\leq m\leq n$, put $\beta=\sqrt{n-1}\tan(\pi/m)$. If $\beta\leq1$, there are explicit $n$-dimensional Hessians for which the norm ratio is at least $\sec^m(\pi/m)>1$ at $\eta=2\beta/(1+\beta)$. |
| `universal_radius_upper` | $\eta_*(m,n)\leq\min(1,8\sqrt n/(m+\sqrt n))$ for $n\geq2$ and $1\leq m\leq n$. |
| `first_axis_crossing` | The unique root $\theta$ of $\cos(m\theta)=-\cos^m\theta$ in $(\pi/(2m),\pi/(m+1))$ gives a finite upper bound by substituting $\theta$ for $\pi/m$ in the step-size formula. |
| `full_pass_asymptotic_upper` | For every $c>2\pi$, all sufficiently large $n$ satisfy $\sqrt n\,\eta_*(n,n)<c$. |

The finite obstruction comes from a two-coordinate recurrence. For $\beta=\eta/(2-\eta)$, the normalized shuffled mean has Rayleigh quotient $\operatorname{Re}(1+i\beta/\sqrt{n-1})^m$ on the simplex axis. At a half-turn its value is $-\sec^m(\pi/m)$. The earlier crossing gives a smaller upper bound for finite $m$. Determining the optimal universal full-pass asymptotic constant remains an open mathematical question in the source.

The manuscript also proves the comparison for $\eta\leq\sqrt n/(3m+\sqrt n)$ by controlling higher-order terms relative to a quadratic energy. That general sufficient bound, and hence the two-sided order theorem, remain to be formalized for arbitrary $m$. Lean verifies the signed permutation expansion, singleton cancellation, the quadratic energy estimates of Lemma 2.2, and the final normalization at that exact learning rate. The outstanding step is to bound the higher-order remainder by the concrete quadratic energy for every pass length.

## Proof files

- [SamplingMeans.lean](SamplingMeans.lean) defines ordered sampling, the comparison, and its uniform radius.
- [CenteredComparison.lean](CenteredComparison.lean) proves the independent expectation and the noncommutative two-step variance identity and norm bound.
- [SamplingExpansion.lean](SamplingExpansion.lean) proves the uniform marginal law. [DistinctExpansion.lean](DistinctExpansion.lean) gives the finite permutation sieve. [CenteredWords.lean](CenteredWords.lean) bounds centered distinct-label sums by their endpoint contributions, and [DegreeBounds.lean](DegreeBounds.lean) proves the scalar degree estimates.
- [QuadraticEnergy.lean](QuadraticEnergy.lean) proves the order bounds for the actual quadratic energy and correction. [LearningRate.lean](LearningRate.lean) translates the remaining relative estimate back to the original step size.
- [SimplexObstruction.lean](SimplexObstruction.lean) constructs the Hessians, checks their Loewner bounds, and solves the exact recurrence.
- [SharpRadius.lean](SharpRadius.lean) proves the first negative crossing and the finite and asymptotic estimates for the radius.

## Verification

The project pins Lean 4.35.0 and mathlib in the Lake manifest.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
bash scripts/verify-comparator.sh
```

The last command uses Linux with unprivileged user namespaces and Bubblewrap. It compares [Challenge.lean](Challenge.lean) with [Solution.lean](Solution.lean) using Lean and the toolchain's bundled NanoDa and con-ron kernels. The challenge contains the private statement specifications. The solution imports the proof modules independently. The axiom audit checks their private and public declarations against the three standard Lean axioms.

The [Palomar metadata](formalization.yaml) describes the correspondence with the source.

Released under the [Apache License 2.0](LICENSE).
