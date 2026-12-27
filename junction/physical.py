"""Check the constant-density coexistence example with a lumped lattice."""
import mpmath as m
m.mp.dps=50
b,c,y=m.mpf('0.6'),m.mpf('0.4'),m.mpf('1.2')
def mean(x,r):
    if not r: return x+m.mpf('.98')
    z=m.sqrt(r)
    h=m.tanh(x*z)
    v=m.cosh(b*z)+m.sinh(b*z)*h
    return (m.cosh(z)-1+m.sinh(z)*h+v*m.sinh(c*z)*m.tanh(y*z))/r

def lattice(x,r,N):
    # Unit diffusivity. Linear nodal elements, lumped masses, no reset.
    # Edge conductance 1/dx. Each incident mesh cell contributes dx/2.
    def add_edge(length,load):
        n=int(m.ceil(N*length))
        dx=length/n
        for i in range(n):
            load+=r*dx/2
            load=load/(1+dx*load)+r*dx/2
        return load
    # Propagate hitting transform normalized to one at launch.
    a=add_edge(x,0)
    f=1
    for length in (b,c):
        n=int(m.ceil(N*length))
        dx=length/n
        for i in range(n):
            a+=r*dx*f/2
            f+=dx*a
            a+=r*dx*f/2
        if length==b: a+=f*add_edge(y,0)
    return (f-1)/r
def report(*xs):
    print(' '.join(m.nstr(t,18) for t in xs))
if __name__=='__main__':
    slope=lambda x,r:m.diff(lambda t:mean(x,t),r)
    x,r=m.findroot((lambda a,t:mean(a,t)-mean(a,0),slope),(1.0485,.279))
    z=m.findroot(lambda t:slope(x,t),.09)
    assert 0<z<r and m.diff(lambda t:slope(x,t),z)<0
    m0=mean(x,0)
    report('x*, r*, barrier rate, mean, relative barrier',x,r,z,m0,mean(x,z)/m0-1)
    report('reset count at r*, change per time unit of delay',r*m0)
    for n in (20,40,80,160,320,640,1280):
        p,q=(lattice(x,t,n) for t in (z,r))
        report('mesh, relative rise and residual at optimum',n,p/m0-1,q/m0-1)
    assert abs(q/m0-1)<m.mpf('1e-7') and p>m0
