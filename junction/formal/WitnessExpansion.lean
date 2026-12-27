import WitnessSquare
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable [Euclidean R] {z' u : C R}

/-- t is centered at s. In this formula b=P''/B* and d=2P'/B*,
    νᵢ=1/(μᵢ+s), wᵢ is the i-th contribution to p₁(s)/B*.
    The bound at the center is split into positive terms. -/
structure Expansion (B s : R) (z u : C R) : Prop where
  data : ∃ (F b d g : C R) (S : J2 R) (x y e H T : R)
      (ν w : Nat → R) (q : Nat → C R),
    0≤x ∧ 0≤y ∧ 0≤e ∧ 0≤H ∧ 0≤T ∧ T^2≤2*(x*T) ∧
    Size B 1 x S.value ∧ Size B 1 e S.first ∧ Size B 1 T S.second ∧
    Size B 1 y b ∧ Size B 1 H d ∧
    mag (S.first-real e)≤B*T ∧
    mag (real e*(z-real s)-(S.value-real x))≤B*T ∧
    F=z-real s ∧ (∀ i, 0≤w i ∧ 0≤ν i ∧ ν i≤B ∧
      (real 1+F*real (ν i))*q i=real 1 ∧
      mag (real 1+F*real (ν i))≤B ∧ mag (q i)≤B) ∧
    x*y≤1 ∧ e*H≤1 ∧
    (∀ n, Moments.partialSum (fun i => w i*(2*(e-x*ν i)^2+x*T)) n ≤ 1) ∧
    (let f := fun i => S.first*(real 1+F*real (ν i))-S.value*real (ν i)
     Limit (fun i => real (w i)*(q i*(S.value*S.second)+
       real 2*(q i*q i*q i)*(f i*f i))) g) ∧
    u=S.value*b+S.first*d+g

theorem expandIdentity (x e t : R) (v f h : C R) :
    f*(real 1+h*real t)-v*real t=
      real (e-x*t)+(f-real e)*(real 1+h*real t)+(real e*h-(v-real x))*real t := by
  apply Bridge.ext <;> simp <;> grind

theorem Expansion.squareSum (l : Expansion B s z' u) :
    SquareSum B u := by
  obtain ⟨F,b,d,g,S,x,y,e,H,T,ν,w,q,
    px,py,pe,ph,pt,t,a,v,r,c,h,m,k,rfl,mo,l1,l2,p,b1,j⟩ := l.data
  have t1 := mul_nonneg px pt
  have s1 := v.mul h
  have s2 : Size B 2 1 (S.first*d) := by
    apply le_trans s1
    exact mul_le_mul_of_nonneg_left l2 sq_nonneg
  refine ⟨_,_,_,_,_,_,_,T,x*T,_,_,j,a,c,px,py,l1,s2,t1,b1,?_,p⟩
  intro i
  obtain ⟨t2,t3,t4,_,t5,t6⟩ := mo i
  refine ⟨_,_,_,_,_,t6,a.mul r,⟨?_,t⟩,t2,rfl,rfl⟩
  exact ⟨_,_,_,_,m,k,t5,t3,t4,expandIdentity _ _ _ _ _ _⟩

#print axioms Expansion.squareSum

end Witness
