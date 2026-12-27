# Positive restart delay and prescribed optimal rates

The Lean 4.28 development proves a sharp interpolation result in the finite-state model. It counts transient states of the active chain. The reset clock is off during the delay. Each reset samples the same law used for the initial state and incurs a fresh independent charge.

## Statements

- `PaidKnots.crossings` fixes an $N$-state serial generator before any of the $N$ nonnegative knots are chosen. For each multiset of knots, a strictly positive starting law and positive mean charge $h<1$ realize precisely that multiset of contacts with the level $1-h$. The polynomial identity below records repetitions and gives the sign on the entire nonnegative axis.
- `PaidKnots.multiplicities` proves the exact rational order at every nonnegative rate. It counts occurrences in the given list, including at zero. Order zero means that the rate does not hit the target level.
- `PaidKnots.exact` gives one generator for all lists of $k$ distinct positive rates and a flag $z$ for including zero. For $k+z>0$ it uses $N=2k+z$ active states. Every requested point is a strict local minimum attaining the common global value $1-h$. There are no other local minima. This includes the single-state case $k=0,z=1$.
- `PaidKnots.count` proves the matching necessary bound $2k+z\le N$ for any physical finite chain with a normalized law and positive mean delay. The local minima can have different heights. It freezes the model at the supplied parameter value, removing any regularity assumption about the control.
- `PaidKnots.Witness.events` identifies the objective with the limit of event-truncated elapsed times for every finite law of independent nonnegative charges of mean $h$, including constant $h$. It supplies existence of the clock and delay inputs. See [the event model](serial-bridge.md) for the survival-integral and probability-space scope.

Both the starting law and the mean delay may depend on the requested knots. The generator stays fixed across the family.

## Construction

Write $n=N-1$ and use the [serial graph](SerialGraph.lean) with rate $a$ in state $N$ and rate two elsewhere. Fix a sufficiently small $e>0$ depending only on $N$. Put
$$
D(r)=(r+a)(2+r)^n,\qquad a=1-(-1)^N e .
$$
For nonnegative knots $s_i$ set
$$
q(r)=\prod_{i=1}^N\frac{r-s_i}{1+s_i},\qquad
c=\prod_{i=1}^N(1+s_i)^{-1},\qquad
\beta=\frac{e}{1+ce},\quad h=c\beta .
$$
Then $q(-1)=(-1)^N$, $0<c\le1$, and $p=q-cD$ has degree at most $n$. Evaluating at $-1$ gives $a=1-\beta p(-1)$, the compatibility equation for the serial inverse. The coefficient norm of $q-cr^N$ is at most one. The coefficient norm of $D-r^N$ is bounded uniformly over $0<a\le2$ by $C_0=2$, $C_{j+1}=3C_j+2$ at $j=n$. Thus $B=1+C_n$ works for $p$. One may take any positive $e$ with
$$
4e<1,\qquad e\,4^n(2^{n+1}-1)B<1 .
$$
The proof uses the serial inverse with perturbation $\beta\le e$. It also works for general normalized targets satisfying the leading-coefficient and remainder bounds in `PaidKnots.design`.

For active mean $M$, the inverse produces $A=DF$ with $F$ the single-attempt absorption transform. The polynomial $A$ is positive on the nonnegative axis, and
$$
(M-1)A=\beta p,\qquad (1+rM)A=D .
$$
The endpoint is included by a bounded-difference-quotient argument. Hence
$$
\big[(1+hr)M-(1-h)\big]A=\beta(q-cD)+hD=\beta q .
$$
Double each positive knot and include zero once if selected. The resulting product is nonnegative on the rate domain and vanishes exactly at the requested locations. The local-minimum count precludes any additional wells. Isolation follows from finiteness of the prescribed set.

## Proof map and reproduction

[PaidKnotsPower](PaidKnotsPower.lean) proves the uniform budgets, compatibility and leading-term cancellation. [PaidKnotsDesign](PaidKnotsDesign.lean) realizes the positive law, proves polynomial clearing and transfers the exact gap to `FiniteChain.withDelay`. [PaidKnots](PaidKnots.lean) supplies the crossing, optimizer and event results. [PaidKnotsOrder](PaidKnotsOrder.lean) proves contact order by factoring each knot and showing uniqueness via a one-sided polynomial identity. [PaidKnotsSharp](PaidKnotsSharp.lean) proves minimality and strictness.

With the imported modules compiled, run in this directory

```sh
for name in PaidKnotsPower PaidKnotsDesign PaidKnots PaidKnotsOrder PaidKnotsSharp
do
  LEAN_PATH=. lean -j 2 -o "$name.olean" "$name.lean" || exit 1
done
```

The construction uses linearly ordered fields. The event limits and the local upper bound also use `Upper.CompleteUnit`. Contact order is expressed algebraically as the unique power remaining after division by a rational factor nonzero at the selected rate. No analytic derivative convention is required at the endpoint.
