import CondenseBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Horizon
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω ν ψ β : Nat → R} {s K M δ x y a b X Y : R} {U V : R → YLow.Jet R}
  {A B D G Q P₀ S₀ V₀ W₀ : Map R} {n i j N k : Nat} {m F : Table R} {u z : C R}
open Backdrop
def node (Q P S G : Map R) : Map R := fun z => Q z*P z + S z*G z
def branch (Q V W G : Map R) : Map R := fun z => Q z*V z + (z*W z)*G z

theorem branchNeg (v : Sky δ V₀) (w : Sky δ W₀)
    (q : (Q (real (-x))).im=0) (g : (G (real (-x))).im=0) :
    (branch Q V₀ W₀ G (real (-x))).im=0 := by
  simp only [branch,addIm,mulIm,v.axis,w.axis,realIm,q,g]
  grind

theorem branchReal {q : R} (v : Sky δ V₀) (w : Sky δ W₀)
    (e : Q (real x)=real q) (t : G (real x)=real (q*X)) :
    branch Q V₀ W₀ G (real x)=real (q*((V₀ (real x)).re+x*(W₀ (real x)).re*X)) := by
  apply Bridge.ext <;> simp only [branch,addRe,addIm,mulRe,mulIm,v.axis,w.axis,e,t,realIm,realRe] <;> grind

theorem axisIdentity (v : Sky δ V₀) (w : Sky δ W₀)
    (f : Formula K m U V P₀ S₀ V₀ W₀)
    (e : Q (real x)=real y) (t : G (real x)=real (y*(K⁻¹*(U (K⁻¹*x)).v))) (h : 0<x) :
    y*Witness.segment K m 0 x=(node Q P₀ S₀ G (real x)).re+
      (branch Q V₀ W₀ G (real x)).re*(K⁻¹*(V (K⁻¹*x)).v) := by
  rw [branchReal v w e t,Witness.segment,Witness.resize,Semiring.pow_zero,f x h]
  simp only [node,addRe,mulRe,e,t,realIm,realRe]
  grind

theorem nodeCloud (p : Sky δ P₀) (s : Sky δ S₀)
    (pp : 0<(P₀ (real (32*δ))).re) (sp : 0<(S₀ (real (32*δ))).re)
    (qg : ∀ z,mag z≤288*δ → ∀ j,Germ j Q z) (qb : ∀ z,mag z≤288*δ → mag (Q z)≤2^(9*n))
    (g : Cloud δ (10*n+4) G X) (nn : 0≤X) :
    Cloud δ (10*n+72) (node Q P₀ S₀ G)
      ((P₀ (real (32*δ))).re+(S₀ (real (32*δ))).re*X) :=
  (((Cloud.ofSky p).scale qg qb).relax (by omega) (le_of_lt pp)).add
    (((Cloud.ofSky s).mul g).relax (by omega) (mul_nonneg (le_of_lt sp) nn))

theorem branchCloud (h : 0<δ) (v : Sky δ V₀) (w : Sky δ W₀)
    (vp : 0<(V₀ (real (32*δ))).re) (wp : 0≤(W₀ (real (32*δ))).re)
    (qg : ∀ z,mag z≤288*δ → ∀ j,Germ j Q z) (qb : ∀ z,mag z≤288*δ → mag (Q z)≤2^(9*n))
    (g : Cloud δ (10*n+4) G X) (nn : 0≤X) :
    Cloud δ (10*n+72) (branch Q V₀ W₀ G)
      ((V₀ (real (32*δ))).re+32*δ*(W₀ (real (32*δ))).re*X) :=
  (((Cloud.ofSky v).scale qg qb).relax (by omega) (le_of_lt vp)).add
    ((((Cloud.coordinate h).mul (Cloud.ofSky w)).mul g).relax (by omega)
      (mul_nonneg (mul_nonneg (by grind) wp) nn))
#print axioms branchCloud
#print axioms axisIdentity
end Prism.Horizon
