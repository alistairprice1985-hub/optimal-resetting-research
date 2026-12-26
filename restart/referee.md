# Adversarial check of the restart theorem

**Verdict.** I found no counterexample under the stated hypotheses. I helped derive the primary construction, so this is a second derivation and stress test by the same AI contributor. It is neither independent peer review nor a priority assessment.

## Where a proof could fail

1. **Restart semantics.** Each attempt must use a fresh independent draw from the same transient-state distribution. It must restart instantaneously with no switching cost. A single random initial state reused throughout the experiment generally leads to a different mean. In the stated model, let $Q$ be the transient subgenerator, $p$ the starting row, and $H=p(rI-Q)^{-1}\mathbf 1$. By integrating the transient probability against the exponential survival function, $H$ is the mean duration of one attempt. The probability of a reset before absorption is $rH$. Consequently $M=H/(1-rH)$. This provides a separate route to the degree bound.
2. **Spurious degree or cancellation.** Put $B=p\operatorname{adj}(rI-Q)\mathbf 1$ and $D=\det(rI-Q)$. Then $M=B/(D-rB)$. The leading coefficient of $B$ is $p\mathbf 1=1$ at degree $N-1$. Thus $D-rB$ has degree at most $N-1$. Its constant coefficient is nonzero by transience, including at $t=0$. The numerator of $M(r,0)-M(0,0)$ over this denominator has degree at most $N-1$ and has a zero at zero. Common factors away from zero cannot increase its order there. Identical vanishing is excluded by nonconstancy. This also checks the manuscript's cancellation by $r^2$, which uses $M(0,t)=(D'(0,t)-A'(0,t))/A(0,t)$ with primes in $r$.
3. **Regularity of minimizers.** Nothing requires differentiability, uniqueness, or continuity of the selected minimizer away from its limit. The rational formula has a denominator bounded away from zero on a small closed rectangle about the origin. The coefficients are continuously differentiable in $t$, so $M_r$ is uniformly Lipschitz in $t$ there. If the critical contact has order $m$, its derivative has leading nonzero coefficient at order $m-1$. At any positive stationary point close to zero this gives $cr^{m-1}\le Ct$ with $c>0$. For $r<1$, $cr^{N-2}\le cr^{m-1}$ when $N\ge2$. The direction of this comparison is important. A single state always gives a constant objective. Two states give either a constant objective or $m=1$, which precludes approaching interior stationary points.
4. **Positive realization.** At $r=-1$, $D=(-1)^n\varepsilon$ in the fixed-rate construction, exactly canceling the perturbation. The numerator after division has degree at most $n+1$, even at $n=1$ when the leading coefficient depends on $t$. The last term in the mixture is $a z^{n+2}/g$. It cannot alter the first $n+1$ positive-degree coefficients. Direct substitution gives
   $$(2-z)g(F-F_0)/\varepsilon=-2z(1-z)^{n+2}+t2^{1-n}z^n(1-z)^2(2-z).$$
   The inverse series of $g$ has absolute sum $1/a\le1/(1-\varepsilon)$. The paper's bound on the total coefficient change is strict, including $n=1$, where its numerical upper bound is $20/255<1/4$. Normalization controls the final weight, too. The representation has no hidden initial mass at time zero. Reordering stages for the fixed-start variant preserves the conditional waiting-time law because each departure destination is independent of that stage's holding time.
5. **Global versus local.** For $0<t<1/2$, arbitrarily small positive $r$ give $M<1$. All $r\ge1$ give $M\ge1$, including when $n=1$. Hence an optimum exists and every optimum has $r^n<2t$. The scaled candidates lie in the fixed interval $[0,2]$. Its entire image under $r=t^{1/n}x$ is admissible. Uniform convergence follows from the positive limit $A(0,0)=a2^{n+1}$. The limiting function has derivative proportional to $(n+1)x^n-1$ and a unique minimum there. Thus no second global branch can have a different leading constant. For $t\le0$ the objective gap is strictly positive off the origin.
6. **Alternative realization.** Its denominator has leading coefficient $1+\varepsilon$, which must be retained when clearing the product basis. It is a nonzero common factor and does not affect the dimension argument. Choose disjoint intervals around the simple negative roots at zero perturbation. Opposite endpoint signs persist uniformly for $|t|\le1$, forcing one root per interval and exhausting the degree. The roots are simple and smooth by the implicit function theorem. At zero perturbation the probability of reaching stage $j$ is $j/N$, so each absorption weight is $1/N$. Compactness makes positivity uniform. Here $M-1=\varepsilon r(r^n-t)/B$ has the claimed sign and its scaled limiting objective has the same minimizer as the main family.
7. **Formal scope at the time of this audit.** The [expanded proof](FORMAL.md) supersedes this assessment.  Differentiating the exact gap gives the displayed stationary equation without division by that gap. The term multiplied by $A_r/A$ has magnitude at most $2rt$, so the error bound follows. The Lean statements reviewed cover the resulting inequality, a comparison of powers and the cleared scalar budget. They do not constitute a formal proof of the probabilistic or analytic reductions.

## A nearby false extension

The nonconstant-critical-objective hypothesis matters. Use the same formulas with $n=1$, replacing $t$ inside the square bracket by $u=\sqrt{|t|}$ and choosing $\varepsilon=t^2/256$. The rate $a=1-\varepsilon$ and mixture weights are continuously differentiable through zero, since $u$ only enters as $\varepsilon u=|t|^{5/2}/256$. Positivity persists near zero. At zero the objective is identically one. For $t>0$ the same rescaling, now dividing by $\varepsilon u^2$, gives $r_*\sim\sqrt{t}/2$ since the denominator tends to four. This violates the three-state linear bound if the exclusion is removed. It leaves the actual theorem intact.

## Additional exact test

I ran the following distinct calculation with Python's rational arithmetic. It extracts the first weights by power series and computes one-attempt success recursively. For $N=3,\ldots,42$ and both endpoint controls all weights were positive, and all 1,880 exact evaluations passed. The cleared identity has degree at most $n+2$, so $n+3$ distinct arguments suffice for each instance. This finite test supplements the all-orders argument.

```python
from fractions import Fraction as F
from math import comb
for n in range(1,41):
    eps=F(1,16**(n+1))
    a=1+(-1)**n*eps
    for t in [-1,1]:
        # Expanding (2-z)g(F-F0)/eps by hand.
        w=[]
        older=old=F()
        for k in range(1,n+2):
            q=-2*(-1)**(k-1)*comb(n+2,k-1)
            if k==n:q+=F(2*t,2**(n-1))
            if k==n+1:q-=F(5*t,2**(n-1))
            cur=(q+(6-2*a)*old-(2-a)*older)/4
            assert isinstance(cur,F)
            w.append(F(1,2**k)+eps*cur)
            older,old=old,cur
        w.append(1-sum(w))
        assert min(w)>0
        for r in range(n+3):
            # backward induction, attempting once, on a serial CTMC
            # H_k means success before restart with k stages remaining
            H=F(1)
            G=F()
            for j,prob in enumerate(w):
                rate=2 if j<n+1 else a
                H=H*rate/(rate+r)
                G+=prob*H
            assert (1-(1+r)*G)*(r+a)*(r+2)**(n+1)==eps*r*r*(r**n-t*(1+r))
print("Passed 80 endpoint choices and 1880 exact rational evaluations, N=3 through N=42")
```
