"""Regenerate comparison.pdf with matplotlib and mpmath from the paper equations."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from physical import mean
import mpmath as m

def two(x,r):
    if r==0:return m.mpf('.5')+15*x
    z=m.sqrt(r)
    t=m.sqrt(10)*m.tanh(x*m.sqrt(10*r))
    return ((m.cosh(z)-1)*(1+t*t/2)+m.mpf('1.5')*m.sinh(z)*t)/r

def solve(f,guess,peak):
    der=lambda x,r:m.diff(lambda t:f(x,t),r)
    a,y=m.findroot((lambda x,r:f(x,r)-f(x,0),der),guess)
    u=m.findroot(lambda r:der(a,r),peak)
    return a,y,u

plt.rcParams.update({"font.size":9,"axes.spines.right":False,"axes.spines.top":False,
    "axes.edgecolor":"#728089","text.color":"#18324b","axes.labelcolor":"#18324b",
    "xtick.color":"#344755","ytick.color":"#344755","pdf.fonttype":42})
fig,axs=plt.subplots(1,2,figsize=(7.0,2.62),layout="constrained")
for ax,f,guess,guesspeak,title,stop,lab in [
        (axs[0],mean,(1.0485,.279),.09,"A   Uniform density",.342,"0.00555%"),
        (axs[1],two,(.49,1.62),.33,"B   Tenfold contrast",2.08,"2.14%")]:
    a,y,u=solve(f,guess,guesspeak)
    base=f(a,0)
    def rise(r):return float(100*(f(a,r)/base-1))
    print(title,*(m.nstr(v,14) for v in [a,y,u,rise(u)]))
    grid=[m.mpf(stop)*i/500 for i in range(501)]
    ax.set_title(title,loc="left",fontsize=10,fontweight="bold",pad=9)
    ax.axhline(0,color="#728089",lw=.8)
    ax.grid(axis="y",color="#e1e7eb",linewidth=.65)
    ax.plot(list(map(float,grid)),list(map(rise,grid)),lw=1.9,color="#0a7471")
    ax.scatter([0,float(y)],[0,0],s=24,c="#b04715",zorder=5,clip_on=False)
    ax.annotate(lab,(float(u),rise(u)),xytext=(0,7),textcoords="offset points",
                ha="center",color="#0a625f",fontweight="bold")
    ax.annotate("r = %.3f"%float(y),(float(y),0),xytext=(-4,13),
                ha="right",textcoords="offset points",color="#973c11")
    ax.set_ylim(-rise(u)*.056,rise(u)*1.27)
    ax.set_xlim(0,stop)
    ax.set_xlabel("Reset rate (dimensionless)")
    ax.set_ylabel("Rise in mean time (%)")
fig.savefig("comparison.pdf",metadata={"CreationDate":None})
