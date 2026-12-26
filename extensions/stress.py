"""Exact counterexample search for the two restart bounds. Run without -O."""
import sympy as s

r = s.Symbol("r")
P = lambda expr: s.Poly(expr, r, domain=s.QQ)
def minor(ds, eta):
    u, v = P(1), P(0)
    for d in reversed(ds):
        u, v = P(r+d)*u - v*eta, u
    return u

def trial(kind, N, sign):
    fee = kind in ('fee','delay')
    n = N-1 if fee else N-2
    e = s.Rational(1, 16**(N-1))
    H = e if fee else 0
    eta = 0 if kind == 'serial' else e
    t = s.Rational(sign, 1000**n)
    c = 1+H
    # Set D so that (1+H*r)*D minus the target vanishes at -1/c.
    target = P(e*r**2*(r**n-(0 if kind=='delay' else t)*(1 if fee else 1+r)))
    x = -1/c if fee else -s.S.One
    def residue(a):
        return (1+H*x)*minor([2]*(N-1)+[a],eta).eval(x) - target.eval(x)
    a = -residue(0)/(residue(1)-residue(0))
    ds = [2]*(N-1)+[a]
    D = minor(ds,eta)
    A = (P(1+H*r)*D-target).exquo(P(1+c*r))
    B = (D-A).exquo(P(r))
    if kind == 'delay':
        H -= e*t/B.eval(0)
        assert H>0 and B.eval(1)*abs(t)*2**n<B.eval(0)
        target -= P(e*t/B.eval(0)*r**2)*B
    if kind == 'serial':
        # Independent interpolation at positive rational Laplace arguments.
        def basis(y):
            z = s.Rational(2, 2+y)
            return [z**k for k in range(1,N)]+[a*z**(N-1)/(y+a)]
        p = s.Matrix([basis(y) for y in range(N)]).inv()*s.Matrix(
            [A.eval(y)/D.eval(y) for y in range(N)])
        assert min(p)>0 and sum(p)==1
        Q = s.diag(*([-2]*(N-1)+[-a]))
        for i in range(1,N):
            Q[i,i-1] = -Q[i,i]
    else:
        rem, coeff = B, []
        for k in range(1,N+1):
            coeff.append(rem.nth(N-k))
            rem -= minor(ds[k:],eta)*coeff[-1]
        assert rem.is_zero and coeff[0]==1 and min(coeff)>0
        Q = -s.diag(*ds)
        for i in range(N-1):
            f = coeff[i+1]/coeff[i]
            Q[i,i+1], Q[i+1,i] = f, eta/f
        assert min(-Q*s.ones(N,1)) > 0
        p = s.eye(N)[:,0]
    # Compute from the actual reset generator via Cramer's rule with
    # time cost 1+H*r per unit active time. Interpolate each determinant.
    J, I = s.ones(N,1), s.eye(N)
    Z = -Q + r*(I-J*p.T)
    def determinant(M):
        values = [(y,M.subs(r,y).det(method="domain-ge")) for y in range(N+1)]
        return P(s.interpolate(values,r))
    den = determinant(Z)
    num = sum((p[i]*determinant(Z[:, :i].row_join(J).row_join(Z[:, i+1:]))
               for i in range(N) if p[i]),P(0))*P(1+H*r)
    assert den == A and num == B*P(1+H*r)
    assert num.eval(0) == den.eval(0)
    if sign <= 0:
        assert all(v>=0 for v in (num-den).all_coeffs())
        assert num-den == target.exquo(P(r))
        return
    deriv = num.diff()*den - num*den.diff()
    root = (t/(n+1))**s.Rational(1,n)
    # Rational bracket relative to the proposed leading term.
    k = int(root.evalf(30)*10**10)
    lo, hi = s.Rational(98*k,10**12), s.Rational(102*(k+1),10**12)
    assert deriv.eval(lo)<0<deriv.eval(hi)
    assert deriv.count_roots(0,s.Rational(1,2)) == 1
    # For r>=1/2, r^n/(1+r) >= (1/2)^n/(3/2)>t.
    assert t*3 < s.Rational(2,2**n)

if __name__ == "__main__":
    for mode in ("serial", "reversible", "fee", "delay"):
        for N in range(2 if mode in ("fee","delay") else 3, 10):
            for sign in (-1,0,1):
                trial(mode,N,sign)
            print(mode, N, "passed",flush=True)
