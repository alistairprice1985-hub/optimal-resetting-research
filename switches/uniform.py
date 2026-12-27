"""High-precision stress tests for Section uniform-path, k=2.
Keep *all* graph rates fixed across ordered cost pairs, including ties.
Numerical checks using mpmath. For exact one-price enclosures see joint.py.
"""
import mpmath as mp
from pathlib import Path
from runpy import run_path

helpers = run_path(str(Path(__file__).with_name("test.py")))
add,mul,div,val,certify = [helpers[k] for k in ["add","mul","div","val","certify_sign"]]
mp.mp.dps = 320
Q=mp.mpf
a,b,d,e,tau,t = map(Q, ["1e-4","1e-18","1e-11","1e-25","1e-33","1e-100"])
kappa=tau/2
assert 4*b<=d and 10**6*d<=a and 10**6*e<=b
assert 10**6*d/a<=Q(".5") and 10**6*(4*tau+b)<=d/2 and 10**6*4*tau<=e/2


def suffix(rates,t):
    q=[[],[]]
    for r in reversed(rates):
        h=add(mul(q[0],[1,1/r]),[1/r])
        q.insert(0,add(h,add(q[0],q[1],-1),t*t))
    return q


def check(z,c1,c2):
    rates=[a,a,b,b]+[tau]*z+[kappa]
    H=4*z*tau
    n=len(rates)
    v=suffix(rates,0)
    q=suffix(rates,t)
    p0=[Q(1)]
    for r in reversed(rates[:-1]):
        p0=[kappa/r]+[(1-kappa/r)*x for x in p0]
    L=[Q(1)]
    for x in rates[:-1]:
        L=mul(L,[1,1/x])

    def model(x,y):
        # Expand (W-W(-kappa))*L in the suffix basis.
        W=[Q(0)]
        for r,c,o in [(a,c1,x),(b,c2,y)]:
            W=add(W,[0,0]+div(div(L,r)[0],r)[0],(3+2*o)*c/r)
        if z:
            W=add(W,[0]+div(L,tau)[0],H/tau)
        w0=val(W,-kappa)[0]/val(L,-kappa)[0]
        target,rem=div(add(W,L,-w0),kappa)
        assert abs(rem)<Q("1e-275")
        tmp=[x/kappa for x in target]
        w=[]
        for h in v[1:n]:
            w.append(tmp[-1]/h[-1])
            tmp=add(tmp,h,-w[-1])[:-1]
        w.append(-sum(w))
        p=[x+t*y for x,y in zip(p0,w)]
        assert min(p)>0 and abs(sum(p)-1)<Q("1e-260")
        J=[Q(0)]
        for u,h in zip(p,q[1:]):
            J=add(J,h,u)
        den=add(q[0],J,-1)
        num=[den[0]]+[x*den[0] for x in J]
        Y=[(x-y)/t for x,y in zip(num,den)]
        def score(c,r):
            s,g=val(Y,r)
            u,h=val(den,r)
            y=s/u
            P=1+t*c*r
            return (y-c*r)/P, ((g-h*y)/u*P-c*(1+t*y))/(P*P)
        return score,(p,den,Y)

    def points(u):
        return [b*u[3],a*u[2]],[(tau*u[5] if z else Q(0)),b*u[4]]

    def equations(*u):
        score,_=model(*u[:2])
        eq=[]
        for c,rates_ in zip([c1,c2],points(u)):
            (f,g),(h,j)=[score(c,r) for r in rates_]
            eq.extend([(h-f)/rates_[1],j])
            if rates_[0]:
                eq.append(g)
        return tuple(eq)

    start=[Q(".5"),Q(".5"),1,2*mp.sqrt(c2/c1)-1,1]
    if z:
        start.append(2/mp.sqrt(c2)-1)
    sol=mp.findroot(equations,start,tol=Q("1e-135"),maxsteps=25)
    err=max(map(abs,equations(*sol)))
    assert err<Q("1e-105") and all(0<x<1 for x in sol[:2])
    score,(p,den,Y)=model(*sol[:2])
    intervals=points(sol)
    blocks=[(c1,intervals[0]),(c2,intervals[1])]
    if c1==c2:
        assert abs(sol[3]-sol[4])<Q("1e-105")
        blocks=[(c1,intervals[1]+intervals[0][1:])]
    else:
        assert intervals[1][-1]<intervals[0][0]
    for c,knots in blocks:
        h=score(c,knots[-1])[0]
        for r in knots:
            assert abs(score(c,r)[0]-h)<Q("1e-110"),(mp.nstr(err,7),mp.nstr(abs(score(c,r)[0]-h),7),mp.nstr(sol,5))
            if r:
                assert mp.diff(lambda u:score(c,u)[1],r)<0
            else:
                assert score(c,r)[1]<0
            # Independent full generator evaluation at physical restart rate t*r.
            A=mp.zeros(n)
            for j,s in enumerate(rates):
                A[j,j]=t*(s+r)
                if j:
                    A[j,j-1]=-t*s
                if j<n-1:
                    A[j,j+1]=-t**3*s
                    A[j,j]+=t**3*s
            R=mp.fdot(p,mp.lu_solve(A,mp.ones(n,1)))
            U=(1/R-t*r)/(1+c*t*r)
            assert abs((den[0]*U/t-1)/t-h)<Q("1e-105")
        # Divide the polynomial of the gap by all prescribed contact factors.
        gap=add(mul(den,[h,c*(1+t*h)]),Y,-1)
        for r in knots:
            if not r:
                assert abs(gap[0])<Q("1e-65")
                gap=gap[1:]
            else:
                for _ in range(2):
                    gap,rem=div(gap,-r)
                    assert abs(rem)<Q("1e-68")*max(map(abs,gap))
        if len(gap)>1:
            scale=mp.root(gap[0]/gap[-1],len(gap)-1)
            gap=[x*scale**j for j,x in enumerate(gap)]
        certify(gap,depth=120)
    print("z",z,"costs",mp.nstr(c1,36),mp.nstr(c2,36),"residual",mp.nstr(err,4),flush=True)
    return p


if __name__=="__main__":
    for z in (0,1):
        p=[check(z,x,y) for x,y in [(Q(".5"),Q(".5")),(Q(".5"),Q(1)),
            (Q(1)-Q("1e-30"),Q(1)),(Q(1),Q(1))]]
        dist=lambda a,b: sum(abs(x-y) for x,y in zip(a,b))/2
        assert 0<dist(p[2],p[3])<Q("1e-20")*dist(p[1],p[3])
        print("total variation across tested laws",mp.nstr(max(dist(x,y) for x in p for y in p),6))
