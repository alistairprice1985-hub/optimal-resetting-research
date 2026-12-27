"""Atomic reset design on [0,1], generator d²/dy². See examples.md."""
import argparse
from fractions import Fraction
from math import factorial, isqrt
import mpmath as mp


class Box:
    """Outward-rounded intervals with integer endpoints scaled by S."""
    S = 1 << 420

    def __init__(self, x, hi=None):
        if hi is None:
            a = Fraction(x)*self.S
            self.lo, self.hi = a.numerator//a.denominator, -(-a.numerator//a.denominator)
        else:
            self.lo, self.hi = x, hi

    @staticmethod
    def box(x):
        return x if isinstance(x, Box) else Box(x)

    def __add__(self, y):
        b = self.box(y)
        return Box(self.lo+b.lo, self.hi+b.hi)
    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi,-self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        b = self.box(y)
        v = [self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi]
        return Box(min(v)//self.S, -(-max(v)//self.S))
    __rmul__ = __mul__

    def __truediv__(self, y):
        b = self.box(y)
        if b.lo <= 0:
            raise ArithmeticError("division requires a strictly positive divisor")
        return self*Box(self.S**2//b.hi, -(-self.S**2//b.lo))

    def sqrt(self):
        return Box(isqrt(self.lo*self.S),isqrt(self.hi*self.S)+1)

    def exp(self):
        # Reduce to [0,1], sum through order 120. Tail < 2/121!.
        if self.lo < 0:
            raise ArithmeticError("requires nonnegative argument")
        k = max(0,self.hi.bit_length()-self.S.bit_length()+1)
        v = self/(1<<k)
        if v.hi > self.S:
            raise ArithmeticError("range reduction")
        ans = Box(1)
        for i in range(120,0,-1):
            ans = 1+v*ans/i
        ans += Box(0, 1+2*self.S//factorial(121))
        for _ in range(k):
            ans = ans*ans
        return ans

    def bound(self):
        return max(abs(self.lo),abs(self.hi))


def kernel(y, a):
    # a = sqrt(s)>0, columns K, K_s, K_y, K_sy.
    u = y*a
    if isinstance(a, Box):
        t = u.exp()
        v = Box(1)/t
        C,H = (t+v)/2,(t-v)/2
    else:
        C,H = mp.cosh(u),mp.sinh(u)
    return C, y*H/(2*a),a*H,(H/a+y*C)/2


def moments(k,z):
    # Confluent seed. Shift by one moment if the reflector is included.
    def c(i,m):
        return factorial(2*i)*sum((-m)**j/mp.mpf(factorial(2*(i-j))) for j in range(i+1))
    def hankel(n,m):
        return mp.matrix([[c(i+j+z,m) for j in range(n)] for i in range(n)])
    def det(m):
        return mp.det(hankel(k+1,m))
    m = mp.findroot(det, 4/mp.pi**2, solver='newton')
    if k == 0:
        return [mp.mpf(1),m]
    h = mp.lu_solve(hankel(k,m),mp.matrix([-c(k+i+z,m) for i in range(k)]))
    u = sorted(mp.polyroots([1]+list(h)[::-1],maxsteps=200))
    weights = mp.lu_solve(mp.matrix([[u[j]**(i+z) for j in range(k)] for i in range(k)]),
                          mp.matrix([c(i+z,m) for i in range(k)]))
    return list(map(mp.sqrt,u))+list(weights)+([1-sum(weights)] if z else [])+[m]


class Design:
    def __init__(self, mode, knots):
        self.global_min = mode == "global"
        self.s = sorted(map(Fraction,knots))
        if not self.s or self.s[0]<0 or len(set(self.s)) != len(self.s):
            raise ValueError("use distinct nonnegative rational rates")
        if self.global_min:
            self.z = int(self.s[0]==0)
            self.k = len(self.s)-self.z
        else:
            self.k,self.z = divmod(len(self.s)+1,2)
        self.n = self.k+self.z
        self.size = self.k+self.n+int(self.global_min)

    def unpack(self,x):
        return list(x[:self.k])+([0] if self.z else []),list(x[self.k:self.k+self.n])

    def valid(self,x):
        ys,w = self.unpack(x)
        pos = lambda u: u.lo>0 if isinstance(u,Box) else u>0
        y = [0]+ys[:self.k]+[1]
        return all(pos(b-a) for a,b in zip(y,y[1:])) and all(map(pos,w))

    def system(self,x,scale=1,rigorous=False):
        """Function and Jacobian, applied identically to scalars and intervals."""
        k,n = self.k,self.n
        y,w = self.unpack(x)
        m = x[self.size-1] if self.global_min else 0
        f = [sum(w)-1]
        J = [[0]*k+[1]*n+([0] if self.global_min else [])]
        for rate in self.s:
            if not rate:
                b = sum(wi*yi*yi for yi,wi in zip(y,w))/2
                db = [w[i]*y[i] for i in range(k)]+[yi*yi/2 for yi in y]
                if self.global_min:
                    f.append(1-2*(m+b))
                    J.append([-2*v for v in db]+[-2])
                else:
                    # 24 times M'(0) on the normalization hyperplane
                    f.append(1-sum(wi*yi*yi*yi*yi for yi,wi in zip(y,w))-12*b+24*b*b)
                    der = [4*w[i]*y[i]*y[i]*y[i] for i in range(k)]+[yi*yi*yi*yi for yi in y]
                    J.append([(48*b-12)*v-h for v,h in zip(db,der)])
                continue
            s = Box(rate) if rigorous else scale*mp.mpf(rate.numerator)/rate.denominator
            a = s.sqrt() if rigorous else mp.sqrt(s)
            L,D,_,_ = kernel(1,a)
            cols = [kernel(yi,a) for yi in y]
            c,d,cy,dy = zip(*cols)
            C = sum(wi*ci for wi,ci in zip(w,c))
            E = sum(wi*di for wi,di in zip(w,d))
            dc = [w[i]*cy[i] for i in range(k)]+list(c)
            de = [w[i]*dy[i] for i in range(k)]+list(d)
            if self.global_min:
                h = 1+m*s
                f.extend([L-h*C,D-m*C-h*E])
                J.append([-h*v for v in dc]+[-s*C])
                J.append([-m*v-h*u for v,u in zip(dc,de)]+[-C-s*E])
            else:
                f.append(s*(D*C-L*E)-L*C+C*C)
                J.append([(s*D-L+2*C)*v-s*L*u for v,u in zip(dc,de)])
        return f,J

    def solve(self):
        x = moments(self.k,self.z)
        if not self.global_min:
            x = x[:-1]
        x = mp.matrix(x)
        def newton(x,t):
            for _ in range(24):
                F,J = self.system(list(x),t)
                step = mp.lu_solve(mp.matrix(J),mp.matrix(F))
                x = x-step
                if not self.valid(list(x)):
                    raise ArithmeticError("left admissible set")
                if mp.norm(step,mp.inf)<mp.eps**mp.mpf('0.72'):
                    return x
            raise ArithmeticError("Newton iteration stalled")
        t = mp.mpf(0)
        step = min(mp.mpf(1),1/mp.mpf(max(1,int(self.s[-1]))))
        for _ in range(600):
            v = min(mp.mpf(1),t+step)
            try:
                trial = newton(x,v)
            except (ArithmeticError,ValueError):
                step /= 2
                if step < mp.mpf('1e-30'):
                    raise ArithmeticError("continuation failed, try more digits")
                continue
            x,t = trial,v
            if t==1:
                return list(x)
            step *= mp.mpf('1.55')
        raise ArithmeticError("continuation step budget exceeded")

    def certify(self,x,bits=100):
        """Prove a sup-norm contraction about a dyadic center."""
        if not 1 <= bits < Box.S.bit_length()-1:
            raise ValueError("invalid certificate radius")
        S = Box.S
        rad = S >> bits
        N = self.size
        c = [int(mp.nint(v*S)) for v in x]
        center = [Box(v,v) for v in c]
        box = [Box(v-rad,v+rad) for v in c]
        if not self.valid(box):
            raise ArithmeticError("inadmissible box")
        # Y is an arbitrary exact point matrix once rounded. The certification
        # never assumes the floating-point inverse is accurate.
        _,J = self.system(x)
        Y = mp.matrix(J)**-1
        Y = [[Box(Fraction(mp.nstr(Y[i,j],mp.mp.dps))) for j in range(N)] for i in range(N)]
        F0,_ = self.system(center,rigorous=True)
        _,JX = self.system(box,rigorous=True)
        def dot(a,b):
            return sum((u*v for u,v in zip(a,b)), Box(0))
        b = max(dot(row,F0).bound() for row in Y)
        q = max(sum((int(i==j)-dot(row,col)).bound()
                    for j,col in enumerate(zip(*JX))) for i,row in enumerate(Y))
        if b*S+q*rad >= rad*S:
            raise ArithmeticError("contraction test failed; no existence claim")
        return c,box,Fraction(b,S),Fraction(q,S)

    def mean(self,box,s):
        y,w = self.unpack(box)
        if not s:
            return (1-sum(wi*yi*yi for yi,wi in zip(y,w)))/2
        a = Box(s).sqrt()
        C = sum(wi*kernel(yi,a)[0] for yi,wi in zip(y,w))
        return (kernel(1,a)[0]/C-1)/Box(s)


def decimal(x,places):
    """Common center approximation with absolute error below one final unit."""
    v = round(Fraction(x.lo+x.hi,2*Box.S)*10**places)
    if max(abs(x.lo*10**places-v*Box.S),abs(x.hi*10**places-v*Box.S)) >= Box.S:
        raise ArithmeticError("displayed precision not certified")
    return f"{v//10**places}.{v%10**places:0{places}d}"


def run(mode,knots,probe=(),radius=100):
    d = Design(mode,knots)
    x = d.solve()
    centers,X,b,q = d.certify(x,radius)
    print(mode,*d.s)
    print("centers / 2^420:",*centers)
    print("radius 2^-"+str(radius), "scaled residual <=",b," contraction <=",q)
    if b >= Fraction(1,2**180) or q >= Fraction(1,2**50):
        print("WARNING: paper's stronger margins do not apply to these inputs")
    y,w = d.unpack(X)
    for xi,wi in zip(y,w):
        print("site",decimal(Box.box(xi),20),"weight",decimal(wi,20))
    if d.global_min:
        print("minimum",decimal(X[-1],20))
    for s in sorted(set(d.s).union(map(Fraction,probe),[0])):
        print("M",s,decimal(d.mean(X,s),18))
    print()


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode",choices=["global","stationary","examples"],default="examples",nargs="?")
    ap.add_argument("knots",nargs="*")
    ap.add_argument("--probe",nargs="*",default=[])
    ap.add_argument("--digits",type=int,default=100)
    ap.add_argument("--radius-bits",type=int,default=100)
    args = ap.parse_args()
    mp.mp.dps = args.digits
    if args.mode=="examples":
        if args.knots:
            ap.error("Choose global or stationary before your list of rates")
        for mode,knots,probe in [
            ("global",[10,1000],[100]),
            ("global",[0,10,500],[3,100]),
            ("global",[5,100,2500],[30,600]),
            ("stationary",[2,100,10000],[])]:
            run(mode,knots,probe,args.radius_bits)
    else:
        run(args.mode,args.knots,args.probe,args.radius_bits)
