This Lean 4 project formalizes a learning-rate bound for matrix products sampled without replacement. The independent Palomar statements and their proofs are in [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean).

For $n$ Hermitian matrices $0\preceq M_i\preceq I$, write $A_i=I-\eta M_i$ and $G=n^{-1}\sum_i A_i$. Let $R_{m,n}$ be the uniform mean of the ordered products of $m$ distinct updates. With independent sampling the corresponding mean is $G^m$. The universal radius $\eta_{\star}(m,n)$ is the supremum of the $r\in[0,1]$ for which $\|R_{m,n}\|\leq\|G\|^m$ holds at every $\eta\in[0,r]$, for every dimension and every such family.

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
| All partial passes | $\sqrt n/(3m+\sqrt n)\leq\eta_{\star}(m,n)\leq\min(1,8\sqrt n/(m+\sqrt n))$ |
| One or two updates | $\eta_{\star}(m,n)=1$ |
| Full pass, $n\geq16$ | $1/(3\sqrt n+1)\leq\eta_{\star}(n,n)\leq 2b_n/(1+b_n)$, where $b_n=\sqrt{n-1}\tan(\pi/n)$ |

For $3\leq m\leq n$, let $\beta=\sqrt{n-1}\tan(\pi/m)$. If $\beta\leq1$, the simplex Hessians in dimension $n$ violate the norm comparison at $\eta=2\beta/(1+\beta)\in(0,1]$. Their norm ratio is at least $\sec^m(\pi/m)\gt 1$. For a full pass ($m=n$), every $n\geq16$ meets the feasibility condition. [Simplex construction](SimplexObstruction.lean)

For $2\leq m\leq n$, let $\theta_{\star}$ be the unique angle in $(\pi/(2m),\pi/(m+1))$ with $\cos(m\theta_{\star})/\cos^m(\theta_{\star})=-1$. Writing $b_{\star}=\sqrt{n-1}\tan\theta_{\star}$, the crossing theorem gives $\eta_{\star}(m,n)\leq 2b_{\star}/(1+b_{\star})$. This improves the cap $1$ exactly when $b_{\star}\lt 1$. For $m\geq3$ with a feasible half-turn ($\beta\leq1$), it also strictly improves the half-turn bound $2\beta/(1+\beta)$, since $\theta_{\star}\lt \pi/m$. For example, at $m=2,n=3$ the crossing bound is $4/3$ and the exact radius is $1$. [First-crossing theorem](SharpRadius.lean)

For arbitrary mean Hessians, the finite full-pass guarantee is $\eta_{\star}(n,n)\geq a/(\sqrt n+2+a)$ for every $n\geq2$, where $a=\sqrt{(5-\sqrt{17})/4}\approx0.468213$. The scaled universal radius has lower limit at least $a$ and upper limit at most $2\pi$. For every $n\geq16$, a simplex family with mean $I/2$ violates the comparison at some $0\lt \eta\lt 2\pi/\sqrt n$. [Finite lower bound](FullPassEvenDegrees.lean) · [Critical interval witness](FullPassScalarMean.lean)

For families with scalar arithmetic mean $n^{-1}\sum_i M_i=tI$, Lean proves the exact full-pass limit $2\pi$. For each $0\lt c\lt 2\pi$, the whole interval $[0,c/\sqrt n]$ works in every dimension for all sufficiently large $n$. The individual Hessians may be noncommuting. The formal proof for arbitrary mean currently takes two estimates as hypotheses, the relative finite-shuffle correction and the Gaussian gap for a general positive drift. [Scalar-mean theorem](FullPassScalarMean.lean) · [Relative correction at zero drift](FullPassFlatCorrection.lean) · [Gaussian gap at zero drift](FullPassUndamped.lean) · [General conditional theorem](FullPassLimit.lean)

For every positive semidefinite drift, the expected ordered integral expansion converges in matrix norm to the damped Gaussian operator. The pathwise error after keeping terms of degrees below $k$ is at most $(t\|Z\|)^k/k!$, uniformly in the drift. [Ordered integral expansion](FullPassDuhamel.lean)

## Proof of the sufficient rate

The proof expands the actual sampled product around its mean, keeping every intervening power of the mean. After separating the quadratic term, centering eliminates singleton labels from each higher-degree word. Estimates at the two ends of the word bound the remainder in both Loewner directions by the same positive quadratic energy. For $n\geq3$, the cubic coefficient is at most $2/(3\sqrt n)$ and the sum of the higher coefficients is at most $7/12$. Their total is at most $59/60$. [Product expansion](MarkedExpansion.lean) · [Quadratic identity](QuadraticTerm.lean) · [Endpoint estimate](EndpointEstimate.lean) · [Relative remainder](RelativeRemainder.lean)

## Contributions

Yimin Zhong directed the formalization. OpenAI Codex implemented the Lean proofs and the independent Palomar statements. The source results are by Yimin Zhong and Jiaxin Zhou.

## Verification

The project pins Lean 4.35.0 and mathlib. Build and audit with

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
bash scripts/verify-comparator.sh
```

The last command uses Linux, Bubblewrap, and unprivileged user namespaces. It compares the independent challenge and solution in the Lean, NanoDa, and con-ron kernels. The declaration audit includes private helpers and permits only `propext`, `Classical.choice`, and `Quot.sound`. [Palomar metadata](formalization.yaml) · [Apache License 2.0](LICENSE)
