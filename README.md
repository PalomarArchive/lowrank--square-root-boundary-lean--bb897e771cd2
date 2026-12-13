# Learning rates for the shuffled noncommutative AM–GM inequality

Lean 4 proofs of Theorems 1.1 and 1.2 and the regular-simplex obstruction in *Order-sharp step sizes for the shuffled noncommutative AM–GM inequality* by Yimin Zhong and Jiaxin Zhou. The independent Palomar statements and their proofs are in [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean).

For $n$ Hermitian matrices $0\preceq M_i\preceq I$, write $A_i=I-\eta M_i$ and $G=n^{-1}\sum_i A_i$. Let $R_{m,n}$ be the uniform mean of the ordered products of $m$ distinct updates. With independent sampling the corresponding mean is $G^m$. The universal radius $\eta_*(m,n)$ is the supremum of the $r\in[0,1]$ for which $\|R_{m,n}\|\leq\|G\|^m$ holds at every $\eta\in[0,r]$, for every dimension and every such family.

## Verified learning rates

For $n\geq2$ and $1\leq m\leq n$, the sufficient rate and its conclusion are

$$
0\leq\eta\leq\frac{\sqrt n}{3m+\sqrt n}
\quad\Longrightarrow\quad
-\frac{\rho^m}{9}I\preceq R_{m,n}\preceq \rho^m I,\qquad \|R_{m,n}\|\leq\rho^m,
$$

where $\rho=\|G\|$. In positive dimension this equals $1-\eta\lambda_{\min}(n^{-1}\sum_i M_i)$. The proof and the identity for $\rho$ are in [SamplingComparison.lean](SamplingComparison.lean).

| Regime | Verified bounds on the universal radius |
| --- | --- |
| All partial passes | $\sqrt n/(3m+\sqrt n)\leq\eta_*(m,n)\leq\min(1,8\sqrt n/(m+\sqrt n))$ |
| One or two updates | $\eta_*(m,n)=1$ |
| Full pass, $n\geq16$ | $1/(3\sqrt n+1)\leq\eta_*(n,n)\leq 2b_n/(1+b_n)$, where $b_n=\sqrt{n-1}\tan(\pi/n)$ |

At the upper endpoint of the full-pass bracket, explicit matrices of dimension $n$ give a norm ratio of at least $\sec^n(\pi/n)>1$. For a general pass length the first negative crossing on the simplex axis gives a smaller finite upper bound. The scaled full-pass radius has lower limit at least $1/3$ and upper limit at most $2\pi$. The optimal leading constant remains open. [Simplex construction](SimplexObstruction.lean) · [Finite crossing and asymptotics](SharpRadius.lean)

## Proof of the sufficient rate

The proof expands the actual sampled product around its mean, keeping every intervening power of the mean. After separating the quadratic term, centering eliminates singleton labels from each higher-degree word. Estimates at the two ends of the word bound the remainder in both Loewner directions by the same positive quadratic energy. For $n\geq3$, the cubic coefficient is at most $2/(3\sqrt n)$ and the sum of the higher coefficients is at most $7/12$. Their total is at most $59/60$. [Product expansion](MarkedExpansion.lean) · [Quadratic identity](QuadraticTerm.lean) · [Endpoint estimate](EndpointEstimate.lean) · [Relative remainder](RelativeRemainder.lean)

## Verification

The project pins Lean 4.35.0 and mathlib. Build and audit with

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
bash scripts/verify-comparator.sh
```

The last command uses Linux, Bubblewrap, and unprivileged user namespaces. It compares the independent challenge and solution in the Lean, NanoDa, and con-ron kernels. The declaration audit includes private helpers and permits only `propext`, `Classical.choice`, and `Quot.sound`. [Palomar metadata](formalization.yaml) · [Apache License 2.0](LICENSE)
