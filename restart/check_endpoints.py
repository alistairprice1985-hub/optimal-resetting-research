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
