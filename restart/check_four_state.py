"""Exact check of the four-state mean and delay threshold in physics.tex."""
import sympy as s

r, t, H, x, u, lam = s.symbols('r t H x u lam')
a = s.Rational(17, 16)
p = s.Matrix([[15360, 32*(353+16*t), 1199-784*t, 17*(289+16*t)]])/32768
assert sum(p) == 1
for sign in (-1,1):
    assert all(q.subs(t, sign) > 0 for q in p)
Q = s.Matrix([[-2,0,0,0], [2,-2,0,0], [0,2,-2,0], [0,0,a,-a]])
L = r*s.eye(4)-Q
D = L.det()
B = s.expand((p * L.adjugate() * s.ones(4,1))[0])
A = s.expand(D-r*B)
assert s.expand(16*A - (136+196*r+(98+t)*r**2+15*r**3)) == 0
assert s.expand(16*B - (136+(196-t)*r+98*r**2+16*r**3)) == 0
gap = (1+H*r)*B/A-1
assert s.cancel(gap - r*((r**2-t*(1+r))/16+H*B)/A) == 0
assert s.expand(16*(B-17*(1+r)/2) - ((60-t)*r+98*r**2+16*r**3)) == 0
assert s.cancel(gap.diff(r).subs(r,0)-(H-t/136)) == 0
profile = s.cancel(gap.subs(H,lam*t).subs({r:u*x,t:u**2})/u**3).subs(u,0)
assert s.cancel(profile - (x**3-(1-136*lam)*x)/136) == 0
assert s.simplify(profile.subs(x,s.sqrt((1-136*lam)/3)) + (1-136*lam)**s.Rational(3,2)/(204*s.sqrt(3))) == 0
print("PASS four-state resolvent, positivity, exact threshold identities and scaled profile")
