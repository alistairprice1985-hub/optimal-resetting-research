# A sharp bound on how an optimal Poisson restart rate can approach zero

**Research note for independent review**  
Derived by AI utilising a research process developed by Alistair David Bates Price. Priority has not been established. See the [revised paper](physics.pdf), [formal scope](FORMAL.md) and [updated prior-art audit](prior-art.md). This note covers the original instantaneous restart claim only. Cao and Xiao already use the key degree bound.

## Statement

An absorbing continuous-time Markov chain has $N$ transient states. All attempts start from the same probability law on those states. An independent Poisson clock of rate $r$ restarts the attempt immediately from a fresh draw. Let $t$ be a control parameter near zero, with the rates and start law continuously differentiable in $t$. Assume transience also holds at zero. Denote the mean completion time by $M(r,t)$.

Suppose $M(r,0)$ is nonconstant in $r$. If a positive local minimizer $r_*(t)$ tends to zero as $t$ decreases to zero, then $N\ge3$ and

$$r_*(t)=O(t^{1/(N-2)}).$$

For every $N\ge3$ this bound is attained, even with fixed transition rates and an initial law affine in $t$. In the construction, zero is the unique global optimum for $t\le0$ near zero, and **every** global optimum for sufficiently small $t>0$ satisfies

$$r_*(t)\sim (t/(N-1))^{1/(N-2)}.$$

Thus the bound limits how slowly the optimal rate can vanish. The examples with $N>3$ require tuned coefficients. They are compatible with linear scaling at a generic simple transition.

## Upper bound

Write $F(r,t)=E[e^{-rT}]$ for the Laplace transform of the completion time $T$ of one uninterrupted attempt. Each attempt succeeds with probability $F$ and has mean duration $(1-F)/r$, by integrating its survival function. Conditioning on failure and starting afresh gives $M=(1-F)/(rF)$ for $r>0$, continued at zero by $M(0,t)=E[T]$.

For transient generator $Q$ and row start distribution $p$, the transform is $p(rI-Q)^{-1}(-Q\mathbf 1)=A/D$ with $D=\det(rI-Q)$ and $\deg A\le N-1$. Since $A(0,t)=D(0,t)\ne0$, the numerator in

$$ M(r,t)-M(0,t)=\frac{D-(1+r M(0,t))A}{r A} $$

is divisible by $r^2$. After dividing out one power of $r$, the remaining numerator has degree at most $N-1$. At $t=0$ its zero at the origin therefore has order $1\le m\le N-1$, by nonconstancy. Thus $|M_r(r,0)|\ge c r^{m-1}$ for all sufficiently small positive $r$ and some $c>0$. The rational formula after cancellation shows that $\partial_t M_r$ is bounded near the origin. At an interior minimizer, $M_r(r_*(t),t)=0$, so $c r_*^{m-1}\le C t$. This excludes $m=1$ and implies the bound. A single transient state always has a constant objective.

## Sharpness

Put $n=N-2\ge1$. Choose a sufficiently small fixed $\varepsilon>0$ and set

$$a=1+(-1)^n\varepsilon,\quad D=(r+a)(r+2)^{n+1},\qquad
 A=\frac{D-\varepsilon r^2[r^n-t(1+r)]}{1+r}.$$

The numerator defining $A$ vanishes at $-1$, so $A$ is polynomial of degree at most $n+1$ and $A(0)=D(0)$. To prove that $A/D$ is a valid transform, let $z=2/(2+r)$. Expand

$$ A/D=\sum_{k=1}^{n+1} w_k z^k + w_{n+2}\frac{a}{a+r}z^{n+1}.$$

After multiplying by $D$, the displayed basis polynomials have successive degrees $n+1,n,\ldots,0$ with nonzero leading coefficients. Hence the weights exist uniquely, vary continuously with $\varepsilon$ near zero and are affine in $t$. They sum to one at $r=0$. At $\varepsilon=0$, the transform is $1/(1+r)=z/(2-z)$, with weights $2^{-k}$ for $1\le k\le n+1$ and $2^{-(n+1)}$ for the last term, by the geometric series. All weights remain positive for small enough $\varepsilon$ at $t=\pm1$ and hence throughout $[-1,1]$.

An explicit choice is $\varepsilon=16^{-(n+1)}$. Set $g=2-z+(-1)^n\varepsilon z$ and $F_0=z/(2-z)$. Substitution gives
$$
g(F-F_0)=\varepsilon\left[-\frac{2z(1-z)^{n+2}}{2-z}
 +t2^{1-n}z^n(1-z)^2\right],\qquad F=A/D.
$$
For the sum of absolute power-series coefficients, the convolution inequality gives $\|uv\|_1\le\|u\|_1\|v\|_1$. Geometric series yield $\|1/g\|_1\le1/(1-\varepsilon)$ and $\|1/(2-z)\|_1=1$. Thus
$$
\|F-F_0\|_1\le\frac{\varepsilon(2^{n+3}+4)}{1-\varepsilon}<2^{-(n+1)}
$$
since $2^{n+3}+4\le2^{n+4}$ and $1/(1-\varepsilon)<2$ for $n\ge1$. As $a/(a+r)=az/g$, the first $n+1$ positive-degree coefficients of $F$ are precisely $w_1,\ldots,w_{n+1}$. Their total absolute change is bounded by this norm, and so is the change in the last weight by normalization. Each unperturbed weight is at least $2^{-(n+1)}$, proving strict positivity.

Use a serial chain of one exponential stage of rate $a$ followed by $n+1$ stages of rate 2 and then absorption. With probability $w_k$ start with the last $k$ stages remaining. This realizes the transform with exactly $N$ transient states and fixed rates. A fixed initial state is also possible if rates may vary with $t$. Put the rate-$a$ stage last and after each rate-2 stage $k$ absorb with conditional probability $w_k/\sum_{j\ge k}w_j$, otherwise continuing. This second realization preserves the completion law.

The mean without restart is one, and the exact objective satisfies

$$ M(r,t)-1=\varepsilon r[r^n-t(1+r)]/A(r,t). $$

For $r\ge0$, $A>0$ by the transform construction. For $t\le0$ the difference is positive at every $r>0$. For $0<t<1/2$ it is negative at some positive rates and nonnegative for $r\ge 1$, since $r^n/(1+r)\ge1/2$ there. A global minimum exists on $[0,1]$, and every minimizer satisfies $r^n<t(1+r)\le 2t$. Put $r=t^{1/n}x$. Uniformly on $[0,2]$,

$$\frac{M(t^{1/n}x,t)-1}{\varepsilon t^{1+1/n}}
=\frac{x[x^n-1-t^{1/n}x]}{A(t^{1/n}x,t)}
\longrightarrow\frac{x(x^n-1)}{a 2^{n+1}}.$$

The limiting function has a unique minimum at $(n+1)^{-1/n}$. By uniform convergence, every convergent subsequence of the bounded rescaled minimizers has this same limit. This proves sharpness. The perturbation is transverse in the initial slope, $M_r(0,t)=-\varepsilon t/(a2^{n+1})$.

## Evidence, scope and related work

- [Pal and Reuveni, First Passage under Restart](https://doi.org/10.1103/PhysRevLett.118.030603) develop the renewal framework used above.
- [Ray, Mondal and Reuveni, Péclet number governs transition to acceleratory restart in drift-diffusion](https://arxiv.org/abs/1811.08239) raise exponent universality just after Eq. (26). Their physical control parameter is temperature in a drift-diffusion model. Our family changes the distribution over starting states in a finite Markov chain. It leaves their drift-diffusion calculation intact.
- [Pal and Prasad, Landau theory of restart transitions](https://arxiv.org/abs/1904.07590) discuss the linear exponent under a nondegenerate expansion and the vanishing of the next coefficient at tricriticality. Balancing higher powers in a Taylor expansion alone is therefore insufficient grounds for claiming novelty.
- [Matching More Than Three Moments with Acyclic Phase Type Distributions](https://doi.org/10.1080/15326340701300712) and [An Algorithm for Computing Minimal Coxian Representations](https://doi.org/10.1287/ijoc.1070.0228) are relevant to the realization problem. These are bibliographic leads, with no full-text comparison made here.

Targeted Exa searches covered higher-order and multicritical restart transitions, non-universal exponents, finite-state Markov restart optimization, phase-type moment matching and minimal Coxian models. The potentially distinctive claim is the sharp state-count bound together with its attainment by positive serial chains for each order. The search did not establish priority. A further review should compare minimal realization and rational interpolation results, check citations in both directions, and obtain independent mathematical review before submission.

The accompanying SymPy script `check_phases.py` verifies the triangular polynomial decomposition and positivity at both endpoints with exact rational arithmetic for $n=1,\ldots,11$ and $\varepsilon=16^{-(n+1)}$. The coefficient estimate above proves that this choice works at all orders.
