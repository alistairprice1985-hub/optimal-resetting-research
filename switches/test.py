"""Independent numerical tests of the inverse cost construction, with mpmath.

Solve all indifference and stationarity equations for the actual models.
The tiny backward rate is included in the equations, not added after solving.
The numerical checks supplement the analytical proofs. They are not interval
certificates or an independent proof of global optimality.
"""
from itertools import groupby
import mpmath as mp

mp.mp.dps = 100
Q = mp.mpf


def add(p, q, scale=1):
    return [(p[i] if i < len(p) else 0) + (scale*q[i] if i < len(q) else 0)
            for i in range(max(len(p), len(q)))]


def mul(p, q):
    a = [Q(0)] * (len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            a[i+j] += x*y
    return a


def div(p, a):
    # Divide by 1+r/a. Return quotient and remainder in ascending order.
    q = p[:]
    for j in range(len(p)-1,0,-1):
        q[j] *= a
        q[j-1] -= q[j]
    return q[1:], q[0]


def val(p, r):
    return mp.polyval(p[::-1],r,derivative=True)


def certify_sign(p, depth=18):
    """Check positivity of a low-degree residual using Bernstein subdivision."""
    if all(x > 0 for x in p):
        return
    assert depth and p[0] > 0 and p[-1] > 0
    # Substitute r=s/(1+s), then r=1+s. Clear denominators.
    x, y = [], []
    for i, c in enumerate(p):
        x = add(x, [0]*i+[mp.binomial(len(p)-1-i,j)*c for j in range(len(p)-i)])
        y = add(y, [mp.binomial(i,j)*c for j in range(i+1)])
    certify_sign(x, depth-1)
    certify_sign(y, depth-1)


def chain(costs, interior):
    k = len(costs)
    R = Q(1000)
    a = [R**i for i in range(1,k+1)]
    eps = R**(-2*k-1)
    beta = eps**2
    H = 8*costs[0]
    rates = [Q(1)]+([Q(2)] if interior else [])+[b for b in a for _ in range(2)]
    b0 = [1]
    for x in rates[1:]:
        b0 = mul(b0,[1,1/x])
    # Cleared absorption transforms along the reversible path, A_j/A_N.
    basis = [[Q(1)]]
    for i, x in enumerate(rates):
        b = beta if i else 0
        basis.append(add(mul(basis[-1], [1+b/x, 1/x]),basis[i-1],-b/x))

    def model(theta):
        # Compute B0*w in normalized coordinates, avoiding interpolation.
        w = [0]
        for x,t,c in zip(a,theta,costs):
            v = div(div(b0,x)[0],x)[0]
            w = add(w,[0,0]+v,4*t*c/x)
        if interior:
            w = add(w,[0]+div(b0,2)[0],H/2)
        w1 = val(w,-1)[0]/val(b0,-1)[0]
        p = add(b0,[0]+div(add(w,b0,-w1),1)[0],eps)
        weights=[]
        for x in rates:
            p, rem = div(p,x)
            weights.append(rem)
        numerator=[]
        for v,t in zip(basis,weights):
            numerator = add(numerator, v,t)
        den = add(basis[-1],numerator,-1)[1:]

        def obj(i,c,u):
            r = u*(a[i-1] if i else 1)
            f,d = val(numerator,r)
            g,e = val(den,r)
            U = f/g
            h = 1+eps*c*r
            return ((U/h-1)/eps, ((d-U*e)/g*h/eps-c*U)/h**2)

        return obj,(weights,numerator,den)
    def guess(i,c):
        if i==0:
            return Q(2)*(mp.sqrt(H/(2*c))-1) if interior else Q(0)
        t=costs[i-1]/c
        return mp.findroot(lambda z: 8*t*z/(1+z)**3-1, (mp.sqrt(t),2*mp.sqrt(t)))

    return model,guess,eps,[Q(1)]+a,rates,beta


def brownian(costs):
    R = Q(1000)
    k = len(costs)
    scales = [R**(i-k-1) for i in range(k+1)]
    x = [1/mp.sqrt(a) for a in scales]
    u0 = mp.findroot(lambda z: z-2*(1-mp.exp(-z)), 1.5)**2
    m0 = u0/mp.expm1(mp.sqrt(u0))
    def model(theta):
        weights = [scales[0]/a*m0*mp.exp(2)/4*t for t,a in zip(theta,scales[1:])]
        weights = [1-sum(weights)]+weights
        def obj(i,c,u):
            r=scales[i]*u
            s=mp.sqrt(r)
            terms=[p*mp.exp(-s*z) for z,p in zip(x,weights)]
            f=sum(terms)
            e=-mp.fdot(terms,x)/(2*s)
            h=1+c*r
            return r*f/((1-f)*h*scales[0]), (f*(1-f)+r*e*h)*scales[i]/(
                (1-f)**2*h**2*scales[0])
        return obj,(weights,x)
    return model,lambda i,c: 4 if i else u0,Q(1),scales,None,None


def run(kind, cs):
    costs=list(map(Q,cs))
    assert costs==sorted(costs,reverse=True)
    finite=kind!='Brownian'
    k=len(costs)
    data=chain(costs,kind=='positive') if finite else brownian(costs)
    model,guess,eps,scales,rates,beta=data
    start=0
    design=[Q(1)]*k
    blocks=[]
    for cost, copies in groupby(costs):
        end=start+len(list(copies))
        contacts=[]
        for i in range(start,end+1):
            u=guess(i,cost)
            contacts.append((i,len(design) if u else None))
            if u:
                design.append(u)
        blocks.append((cost,contacts))
        start=end

    def residual(*params):
        obj,_=model(params[:k])
        errors=[]
        for c,contacts in blocks:
            wprev=None
            for i,j in contacts:
                w,d=obj(i,c,params[j] if j else 0)
                if j:
                    errors.append(d)
                if wprev is not None:
                    errors.append((w-wprev)/(scales[i] if finite else 1))
                wprev=w
        return errors

    sol=list(mp.findroot(residual,tuple(design),tol=Q('1e-70'),maxsteps=20))
    err=max(map(abs,residual(*sol)))
    obj,record=model(sol[:k])
    weights=record[0]
    assert min(weights)>0 and abs(sum(weights)-1)<Q('1e-80')
    assert err<Q('1e-60') and max(abs(t-1) for t in sol[:k])<Q('.15')
    print(kind,cs,'min p',mp.nstr(min(weights),5),'residual',mp.nstr(err,3),flush=True)
    for c,contacts in blocks:
        locs=[]
        for i,j in contacts:
            u=sol[j] if j else Q(0)
            w,d=obj(i,c,u)
            if j:
                assert u>0 and mp.diff(lambda v:obj(i,c,v)[1],u)<0
            else:
                assert d<0
            r=u*scales[i]
            locs.append(r)
            if finite:
                # Independent unscaled generator solve, including backward rates.
                n=len(rates)
                mat=mp.zeros(n)
                for h,x in enumerate(rates):
                    mat[h,h]=r+x+(beta if h else 0)
                    if h: mat[h,h-1]=-beta
                    if h+1<n: mat[h,h+1]=-x
                t=mp.fdot(weights,mp.lu_solve(mat,mp.ones(n,1)))
                direct=(1/t-r)/(1+eps*c*r)
                assert abs(direct-(1+eps*w))<Q('1e-70')
        assert all(x<y for x,y in zip(locs,locs[1:]))
        if finite:
            # Remove the prescribed roots of the supporting polynomial.
            _,num,den=record
            v=1+eps*w
            p=add(mul(den,[v,v*c*eps]),num,-1)
            for r in locs:
                if r==0:
                    assert abs(p[0])<Q('1e-65')
                    p=p[1:]
                else:
                    for _ in range(2):
                        p,z=div(p,-r)
                        assert abs(z)<Q('1e-55')*max(map(abs,p))
            if len(p)>1:
                scale=mp.root(p[0]/p[-1],len(p)-1)
                p=[x*scale**j for j,x in enumerate(p)]
            certify_sign(p)
        else:
            # Probe six decades beyond either side of the prescribed sites.
            for m in range(-600,(3*k+6)*100+1):
                v=obj(0,c,mp.power(10,Q(m)/100))[0]
                assert v<=w+Q('1e-60')
        print('  C',mp.nstr(c,5),'rates',', '.join(mp.nstr(eps*r,13) for r in locs),flush=True)


if __name__=='__main__':
    for model in ('serial','positive','Brownian'):
        run(model,[3,1])
        run(model,[2,2])
        run(model,[3,3,1])

