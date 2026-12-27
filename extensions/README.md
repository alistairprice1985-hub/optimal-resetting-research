# Restart with a refractory period and reversible active dynamics

Unrefereed derivation by AI utilising a research process developed by Alistair David Bates Price. This extends [the zero-delay note](../restart/physics.md). Priority remains unverified.

The main [paper](../restart/physics.pdf) includes the sharp exponent bounds and fixed-generator results. The [formal development](../restart/FORMAL.md) verifies both exponents with serial witnesses and the state-count results. This supplement treats a different realization involving reversible active dynamics, which remains a written proof.

## Result

Use the same finite chain and regularity assumptions as in the zero-delay note. After each interrupted attempt, pause for an independent nonnegative time of finite mean $H$ before restarting. The restart clock runs only while active. The number $N$ counts transient states during an attempt, excluding the clock and delay mechanism.

* At $H>0$, a positive local minimizer tending to zero requires $N\ge2$ and satisfies $r_*=O(t^{1/(N-1)})$. This holds for constant or continuously differentiable $H(t)$ positive at zero.
* For each $N\ge2$ the bound is attained by a **fixed** killed birth–death process with deterministic start, varying only $H(t)=H-t$. It is also attained for **constant** $H>0$ with smooth variation of the active rates.
* The same class of reversible active processes attains the zero-delay exponent $1/(N-2)$ for $N\ge3$.

Here reversibility means detailed balance on the transient edges before adding restart. The killed process need not be stationary. The restart mechanism itself need not be reversible.

## Bound

Write $F=A/D$ for the absorption-time transform, $D=\det(rI-Q)$ and $B=(D-A)/r$. The renewal equation adds $H(1-F)/F$ to the immediate restart mean, giving
$$M_H(r)=(1+Hr)B/A.$$
The polynomials $B,A$ have degree at most $N-1$ and $B$ is monic of degree $N-1$. Therefore $M_H(r)-M_H(0)$ has a numerator of degree exactly $N$ for $H>0$ and $A(0)>0$. If the numerator has order $m$ at zero for $t=0$, then $|\partial_r M_H(r,0)|\ge c r^{m-1}$ near zero for small positive $r$. The change of the derivative at fixed $r$ is uniformly $O(t)$ by smooth dependence of the rational coefficients and positivity of $A$ near zero. At the minimizer this rules out $m=1$ and gives $r_*^{m-1}=O(t)$, as required.

## Prescribing the transform

All variables below are dimensionless. In each row choose a small positive $e$. Define $n$, the mean delay $H$, and a polynomial $L$ by

| Case | $n$ | $H$ | $L(r)$ |
|---|---|---|---|
| Immediate | $N-2$ | $0$ | $1+r$ |
| Fixed delay | $N-1$ | $e$ | $1$ |

Let $Q$ have negative diagonal entries $-2,\ldots,-2,-a$, forward rates $\lambda_i$ and backward rates $\eta/\lambda_i$ on the same edges, for a small $\eta>0$. Remaining rates go to absorption. Start at state one. Every contiguous principal minor of $rI-Q$ depends on the edge rates only through $\eta$, by expanding the tridiagonal determinant. Set
$$
A=\frac{(1+Hr)D-e r^2[r^n-t L(r)]}{1+(1+H)r}.
$$
Choose $a$ so the numerator vanishes at $r=-1/(1+H)$. This is an affine equation for $a$. At $e=\eta=0$ it reduces to $a-1=0$ since $D=(r+2)^{N-1}(r+a)$. Thus a unique smooth positive solution exists nearby. The quotient has degree at most $N-1$ because the term of degree $N+1$ cancels in the fixed-delay case. In both cases $A(0)=D(0)$.

Write $D_{k+1:N}$ for the trailing principal determinant after deleting the first $k$ rows and columns, with $D_{N+1:N}=1$. The survival transform from state one has numerator
$$
D\,e_1^\top(rI-Q)^{-1}\mathbf1
=\sum_{k=1}^N\left(\prod_{j<k}\lambda_j\right)D_{k+1:N}
$$
by cofactor expansion. Each trailing determinant is monic of degree $N-k$. Expand $B=(D-A)/r$ uniquely in this basis, obtaining coefficients $c_1=1,c_2,\dots,c_N$. At $e=\eta=0$, we have $A/D=1/(1+r)$, achieved by setting every forward rate to one and killing at rate one in each state. Uniqueness gives $c_k=1$ for all $k$ there. By continuity the coefficients remain positive. Setting $\lambda_i=c_{i+1}/c_i$ realizes $B$ and keeps every killing rate positive by continuity. This proves transience and realizes $F=1-r B/D=A/D$. The transient edges satisfy detailed balance with weights $\pi_1=1$, $\pi_{i+1}=\pi_i\lambda_i^2/\eta$. All coefficients and rates depend smoothly on $t$.

The mean is now
$$
M_H(r)-1=\frac{e r[r^n-tL(r)]}{A(r)}.
$$
For $t\le0$ the unique optimum is zero. For small $t>0$ all minimizers are interior and satisfy $r^n< t L(r)$, so $r<1$ and $r^n<2t$. Scaling $r=t^{1/n}x$ and dividing the excess by $e t^{1+1/n}$ gives uniform convergence on $[0,2]$ to $x(x^n-1)/A(0,0)$. The unique minimum yields $r_*\sim(t/(n+1))^{1/n}$ for every global minimizer. To prescribe a different positive constant delay, rescale all times by the same factor.

## Varying only the delay

Freeze the fixed-delay chain just constructed at $t=0$, including its deterministic start. Now let $t$ denote the reduction in mean delay. Exactly,
$$
M_{H-t}(r)-1=\frac{H r^N-t r B(r)}{A(r)}.
$$
For $r\ge0$ both $A,B$ are positive by their transform interpretation. At $t\le0$ zero is uniquely optimal. For small $t>0$ the excess is negative near zero and nonnegative on $[1,\infty)$ since $B(r)/r^{N-1}$ is bounded there. Every global minimizer has $r^{N-1}< t\max_{[0,1]}B/H$. On the resulting bounded rescaled interval, dividing by $t^{N/(N-1)}$ gives uniform convergence to $[H x^N-B(0)x]/A(0)$. Hence
$$r_*\sim\left(\frac{B(0)t}{N H}\right)^{1/(N-1)}.$$
Thus even variation of the delay alone can expose the high-order transition. This requires tuning the original active process.

## Computational challenge

Run `python3 stress.py` with SymPy and assertions enabled. The script checks 90 rational cases across four families. The serial chain uses independent interpolation of its start probabilities. Each reversible chain uses the trailing-minor construction. In every case the script builds the actual reset generator $Q+r(\mathbf1p^\top-I)$ and recomputes the mean by Cramer's rule with cost rate $1+Hr$. It compares polynomials exactly, tests rate validity and checks the sign of the excess for the two nonpositive controls. For the positive controls it counts real stationary roots on $[0,1/2]$ and brackets a minimum within approximately two percent of the predicted leading term. A rounded numerical estimate only sets rational bracket endpoints. The signs and root count are exact. For larger rates the excess is nonnegative by $r^n/(1+r)\ge 2^{-n}/(3/2)$, or in the delay-only case by $B(r)/r^n\le 2^n B(1)$ for $r\ge1/2$ since the coefficients are positive. Positivity of those coefficients also follows from the trailing minors of a strictly diagonally dominant symmetrizable matrix.

Tests use $e=16^{-(N-1)}$, $\eta=e$ on reversible examples, and controls $0,\pm1000^{-n}$, multiplied by $e/B(0)$ in the delay-only experiment. Orders tested are $3\le N\le9$ for zero delay and $2\le N\le9$ for positive delay. The tests do not certify untested orders, arbitrary parameters or the theorem in Lean. No assertion is made that this explicit choice of $e,\eta$ works uniformly in $N$ for the reversible examples.

## Literature and limitations

[Evans and Majumdar](https://doi.org/10.1088/1751-8121/aaf080) studied refractory periods. [Ahmad and Das](https://arxiv.org/abs/2212.07557) analyzed delay and optimal-rate transitions in biased Brownian processes. [Pal and Prasad](https://arxiv.org/abs/1904.07590) give a Landau expansion. [Chen, Li and Huang](https://arxiv.org/abs/2111.01330) studied first passage in discrete absorbing chains under resetting. [Hong et al.](https://arxiv.org/abs/1301.7180) discuss skip-free first-passage distributions, where the location of absorption matters. Our construction permits killing everywhere, so it does not settle the restriction to a single absorbing endpoint. Targeted searches on optimal restart with delay, critical exponents, reversible birth–death chains, phase-type representations and inverse spectral problems did not locate the particular state-count law and construction above. This search is incomplete. The renewal identity, polynomial degree method and tridiagonal cofactor method use existing techniques. Independent review is needed before any claim of priority.
