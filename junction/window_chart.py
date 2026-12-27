"""Generate the illustration in windows.tex. Run in the junction directory."""
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mtick
from windows import BASE, BANDS, TESTS


def percent(r):
    z = math.sqrt(r)
    v = 0.
    for n, p in reversed(BANDS):
        t = math.tanh(n*p*z/100)
        v = p*(v+p*t)/(p+v*t)
    val = (2*math.sinh(z/2)**2*(1+v*v/2)+1.5*math.sinh(z)*v)/r
    return 100*(val/float(BASE)-1)


plt.rcParams.update({"font.size":9, "axes.spines.right":False, "axes.spines.top":False,
    "axes.edgecolor":"#728089", "text.color":"#18324b", "axes.labelcolor":"#18324b",
    "xtick.color":"#344755","ytick.color":"#344755","pdf.fonttype":42})
fig,(a,b) = plt.subplots(1,2,figsize=(7.08,2.7),layout="constrained",width_ratios=(0.8,1.35))
a.set_title("A   Reflecting segment",loc="left",fontsize=10,fontweight="bold",pad=10)
xs, ys = [0], []
for n,p in BANDS:
    xs.append(xs[-1]+n/100)
    ys.append(p*p)
a.stairs(ys,xs,baseline=1,color="#0a7471",lw=1.4,fill=False)
a.stairs(ys,xs,baseline=1,color="#d4ede9",fill=True,zorder=0)
a.set_ylim(-6,340)
a.set_xlim(0,1)
a.set_yticks([1,256])
a.set_xticks([0,.25,.5,.75,1],["0","0.25","0.5","0.75","1"])
a.set_xlabel("Distance from attachment")
a.set_ylabel("Speed density")
a.text(.055,282,"0.02 – 0.09",fontsize=8,ha="left")
a.text(.995,282,"0.95 – 1",fontsize=8,ha="right")
a.text(.51,115,"Unit density\nbetween layers",ha="center",fontsize=8.5)
b.set_title("B   With and without resetting",loc="left",fontsize=10,fontweight="bold",pad=10)
b.axhline(0,color="#728089",lw=.8)
r = [10**(-2.6+3.62*i/900) for i in range(901)]
v = [percent(x) for x in r]
b.fill_between(r,v,0,where=[y<0 for y in v],interpolate=True,color="#d4ede9",zorder=0)
b.plot(r,v,color="#0a7471",lw=1.7)
for (z,_),dx,dy,align in zip(TESTS,[1,-1,2],[-14,8,-15],["center","center","right"]):
    y = percent(float(z*z))
    b.scatter([float(z*z)],[y],c="#b04715",s=22,zorder=4)
    b.annotate(f"{y:+.2f}%".replace("-","−"),(float(z*z),y),xytext=(dx,dy),
               textcoords="offset points",ha=align,color="#973c11",fontsize=8,fontweight="bold")
b.set_xscale("log")
b.xaxis.set_minor_locator(mtick.NullLocator())
b.set_xticks([.003,.01,.1,1,10],["0.003","0.01","0.1","1","10"])
b.set_xlim(min(r),max(r))
b.set_ylim(-6.8,5.3)
b.set_yticks([-6,-4,-2,0,2,4])
b.set_ylabel("Change in mean time (%)")
b.set_xlabel("Reset rate (dimensionless)")
fig.savefig("windows.pdf",metadata={"CreationDate":None})

