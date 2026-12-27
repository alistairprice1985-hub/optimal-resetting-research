"""High-precision numerical cross-check of correction.tex, not a proof.

At the symmetric junction, move the side arm close to its minimum
coexistence length. Use transfer matrices to evaluate the full model,
solve for the actual contacts, and compare to both asymptotic regimes.
"""
import mpmath as mp

mp.mp.dps = 80
rational = lambda p, q: mp.mpf(p) / q
b = rational(1, 2)
g = rational(1, 320)
beta = rational(1, 6)
m0 = mp.sqrt(2)/8


def arm(r, gap, width, length, K):
    """Compute admittance divided by rate from the reflecting end."""
    if not r:
        return length + (K-1)*width
    right = length - gap - width
    h = mp.mpf(0)
    for d, w in ((right, 1), (width, K), (gap, 1)):
        alpha = mp.sqrt(r*w)
        t = mp.tanh(d*alpha)
        h = alpha*(h+alpha*t)/(alpha+h*t)
    return h/r


def audit(e, endpoint):
    K = e**-8
    factor = rational(4, 3) if endpoint else mp.mpf(1)
    vc = (factor*g*b*m0)**rational(1, 4)/mp.sqrt(beta)
    Hc = 2*beta*vc
    H = rational(5, 4)*Hc
    length = mp.sqrt((rational(2, 9) + 8*H*e/3)/K)
    mass = b*(length/4 + 3*length*K/4)

    def scale(r, v, w=0):
        gap = v*e
        thickness = (((1-e**2*w)*b*mass/gap-1)/(K-1)
                     if endpoint else 1-gap)
        assert 0 < thickness <= 1-gap
        x = arm(r, gap, thickness, 1, K)
        y = arm(r, length/4, 3*length/4, length, K)
        if not r:
            M = rational(1, 2)+x+b*y
        else:
            a = mp.sqrt(r)
            M = ((mp.cosh(a)-1)/r + (mp.sinh(a)/a)*(x+b*y)
                 + mp.sinh(a/2)**2*x*y)
        return (gap*(M-rational(1, 2)-mass)/(b*mass)-1)/e**2

    if endpoint:
        z0 = (H-beta*vc)/(2*g)
        w0 = g*z0**2
        high = lambda z,w: scale(e*z,vc,w)
        fun = lambda z,w: (mp.diff(lambda t: high(t,w),z),
                           high(z,w)-scale(0,vc,w))
        z,w = mp.findroot(fun,(z0,w0),tol=mp.mpf("1e-40"))
        assert z>0 and w>b*m0/(3*vc**2)
        assert mp.diff(lambda t:high(t,w),z,2)>0
        approx = (z/z0,w/w0)
        params = (z,w)
    else:
        v0 = vc/2
        x0 = (2*v0/(b*m0))**2
        z0 = (H-beta*v0)/(2*g)
        low = lambda x,v: scale(e**2*x,v)
        high = lambda z,v: scale(e*z,v)
        fun = lambda x,z,v: (mp.diff(lambda t:low(t,v),x),
                             mp.diff(lambda t:high(t,v),z),
                             low(x,v)-high(z,v))
        x,z,v = mp.findroot(fun,(x0,z0,v0),tol=mp.mpf("1e-40"))
        assert 0 < e*x < z and v>0
        assert mp.diff(lambda t:low(t,v),x,2)>0
        assert mp.diff(lambda t:high(t,v),z,2)>0
        assert scale(0,v)>high(z,v)
        approx = (x/x0,z/z0,v/v0)
        params = (x,z,v)
    assert max(map(abs,fun(*params))) < mp.mpf("1e-30")
    error = max(abs(t-1) for t in approx)
    print("zero+positive" if endpoint else "two positives",
          "epsilon", mp.nstr(e,3), "coefficient",mp.nstr(8*Hc/3,12),
          "contact ratios", *(mp.nstr(t,10) for t in approx))
    return error


if __name__=="__main__":
    for endpoint in [False,True]:
        err = [audit(mp.mpf(10)**(-k),endpoint) for k in (6,10,14)]
        assert err[2] < err[1] < err[0] < mp.mpf("0.1")
        assert err[2]<mp.mpf("1e-4")
