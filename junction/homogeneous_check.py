"""Numerical checks for the two stationary scales in the homogeneous-arm theorem.

This script solves the finite-contrast stationary and equal-height equations
using the original transfer formula. It checks the predicted asymptotic
constants. These floating-point checks do not certify global optimality.
"""
import mpmath as mp

mp.mp.dps = 65
F = mp.mpf
one, two, three = map(F, (1, 2, 3))


def sinc(x):
    return mp.sinh(x) / x if x else one


def test(a, d, gamma, delta, b, name, branch):
    c = 1-b
    l, m = 1/(b*c*delta), 1/(b*gamma)
    p, q = (l+m)/2, (l-m)/2
    t, diff = a+d, a-d
    chi = p*t*(t*t-3*diff**2)-2*q*diff**3
    if branch:
        assert chi*branch > 0
    else:
        assert abs(chi) < F("1e-50")

    def H(u):
        return mp.cosh(diff*u)/(p*t*sinc(t*u)+q*diff*sinc(diff*u))

    def G(u):
        return (l*mp.tanh(a*u)+m*mp.tanh(d*u))/u if u else l*a+m*d

    if branch < 0:
        # Interior maximizer of H, using d(log H)/du
        def sign(u):
            den = p*mp.sinh(t*u)+q*mp.sinh(diff*u)
            return 1/u + diff*mp.tanh(diff*u) - (
                p*t*mp.cosh(t*u)+q*diff*mp.cosh(diff*u))/den
        u0 = mp.findroot(sign, (F(".0001"), F(20)/min(a,d)), solver="bisect",
                         tol=F("1e-48"), maxsteps=240)
        assert u0 > 0 and H(u0) > H(0)
    else:
        u0 = F(0)
    lam0 = H(u0)
    alpha = (b*b+c*c)/6
    fast = ((l+m)/(2*alpha))**(one/3)
    price = 3*alpha*fast**2
    step = price/G(u0)
    if branch == 0:
        h4 = -mp.diff(H, 0, 4)/24
        g2 = -(l*a**3+m*d**3)/3
        y0 = -step*g2/(2*G(0)*h4)
        assert y0 > 0
    print(name, "lambda* =", mp.nstr(lam0, 18), "u* =", mp.nstr(u0, 16),
          "shift =", mp.nstr(step, 13))
    for R in map(F, (10**6, 10**12, 10**18)):
        eta = R**(-two/3)

        def direct(r, lam):
            # Return physical mean divided by b c gamma delta R^2
            z = mp.sqrt(r)
            x, y = a*lam/gamma, d*lam/delta
            h, j = gamma*R, delta*R
            f = h*mp.tanh(h*x*z)/z if r else h*h*x
            g = j*mp.tanh(j*y*z)/z if r else j*j*y
            P = sinc(z/2)**2/2
            S = sinc(z)
            V = mp.cosh(b*z)*c*sinc(c*z)
            W = b*c*sinc(b*z)*sinc(c*z)
            return (P+S*f+V*g+r*W*f*g)/(b*c*h*j)

        def small(v, shift):
            lam = lam0+eta*shift
            return direct(v/(R*lam)**2, lam)

        def large(v, shift):
            return direct(v*eta, lam0+eta*shift)

        def equations(v, w, shift):
            ds = mp.diff(lambda x:small(x,shift),v) if branch <= 0 else v
            dl = mp.diff(lambda x:large(x,shift),w)/eta
            return (ds, dl, (small(v,shift)-large(w,shift))/eta)

        v0 = u0*u0 if branch else eta*y0
        v,w,shift = mp.findroot(equations, (v0,fast**2,step), tol=F("1e-45"))
        lam = lam0+eta*shift
        slow_r, fast_r = v/(R*lam)**2, eta*w
        assert 0 <= slow_r < fast_r and lam > lam0
        assert max(abs(i) for i in equations(v,w,shift)) < F("1e-36")
        if branch <= 0:
            assert v > 0 and mp.diff(lambda x: small(x, shift), v, 2) > 0
            assert small(0,shift)>small(v,shift)
        else:
            assert v == 0 and mp.diff(lambda x:small(x,shift),0,direction=1)>0
        assert mp.diff(lambda x:large(x,shift),w,2)>0
        mid = mp.sqrt((slow_r+R**(-4))*fast_r)
        assert direct(mid,lam)>direct(fast_r,lam)
        errors = [shift/step-1,w/fast**2-1,(large(w,shift)-1)/(price*eta)-1]
        if branch <= 0:
            errors.append(v/v0-1)
        dev = max(abs(x) for x in errors)
        print("  R =",mp.nstr(R,3),"rates",mp.nstr(slow_r,11),mp.nstr(fast_r,11),
              "max relative error",mp.nstr(dev,6),flush=True)
        if R == 10**18:
            assert dev < F("1e-8")


if __name__=="__main__":
    test(F(5), one, one, two, one/2, "interior", -1)
    test(2+mp.sqrt(3), one, one, two, one/2, "critical", 0)
    test(two, one, one, two, one/2, "endpoint", 1)
    test(F(7), one, one, one, one/2, "identical reflecting speeds", -1)
    test(one, F(8), one, one, one/3, "opposite orientation", -1)

