import SoftBarrierFine
import SoftBarrierLarge
import BarrierBracket

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust Optical.Taper
namespace SoftBarrier
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {hc : CompleteUnit R}

/-- Keep the same count constant and the same dyadic brackets as
BarrierLink.fineLower. The two arms use one common smoothable profile. -/
theorem small (design : Boundary.Design R) (hc : CompleteUnit R)
    (lo : 0≤L) (hi : L≤1) (left : L≤X) (right : L≤Y)
    (kp : 1≤K) (p : 0<ε) (u : ε≤1) (band : 1≤K*L^2*ε^10)
    (h : (2:R)^j≤K*L^2) (v : ε*(2:R)^n≤1) :
    ∃ b c k w F, 2*b=L ∧ b+c=1 ∧ 1≤k ∧ (j+1)*(n+1)≤8388608*k ∧
      Valid design w ∧ Physical hc b c X Y K w F ∧ Selected k (1+ε) F := by
  by_cases r : 65536≤n
  · obtain ⟨M,u,B,b,α,D,m,k,bl,bk,af,kl,len,pl⟩ := Ripple.many hc p v band h r kp lo hi
    obtain ⟨w,F,z,phys,ridge⟩ := fine design hc pl (by grind) (show b+(1-b)=1 by grind)
      (show 2*b≤X by grind) (show 2*b≤Y by grind)
    rw [bk] at phys
    exact ⟨b,1-b,k,w,F,bl,by grind,kl,len,.inr z,phys,Ripple.weaken p (by grind) ridge.selected⟩
  obtain ⟨b,c,bl,unit,k,kl,t,w,F,z,phys,sel⟩ := large design hc lo hi left right kp (le_refl 2)
  refine ⟨b,c,k,w,F,bl,unit,kl,?_,z,phys,Ripple.weaken p (by grind) sel⟩
  have z := pow_reflect (a:=(2:R)) (m:=j) (n:=55*k) (by grind) (by grind)
  have := Nat.mul_le_mul (show j+1≤56*k by omega) (show n+1≤65536 by omega)
  omega

open Arbor Prism.JunctionLink

/-- Transfer the selected list, including a possible zero, to the canonical mean. -/
theorem canonicalList (g : Medium (fun _ => 1) w w b c d e K)
    (a : Result g hc f) (s : Selected k q f) : Selected k q (physicalMean g hc) := by
  have j := canonical hc g
  have u (r) (l : 0≤r) : f r=physicalMean g hc r :=
    (j.spatial _ l _).mp ((a.spatial _ l _).mpr rfl)
  obtain ⟨v,t,h⟩ := s
  refine ⟨v,?_,?_⟩
  · intro i l
    have x := t i l
    refine ⟨x.1,?_⟩
    intro y r
    rw [←u _ x.1,←u _ r]
    exact x.2 y r
  intro i j x y
  obtain ⟨m,z,p,r,q⟩ := h i j x y
  have l := (t i (by omega)).1
  exact ⟨m,z,p,r,by rw [←u _ l,←u _ (le_trans l (le_of_lt p))];exact q⟩

theorem full (design : Boundary.Design R) (hc : CompleteUnit R) (pd : 0<d) (pe : 0<e)
    (sel : L=1 ∨ L=d ∨ L=e) (lo : 0≤L) (hi : L≤1) (left : L≤d) (right : L≤e)
    (kp : 1≤K) (p : 0<ε) (u : ε≤1) (band : 1≤K*L^2*ε^10) :
    ∃ j n:Nat, (2:R)^j≤K*L^2 ∧ K*L^2≤2^(j+1) ∧ ε*(2:R)^n≤1 ∧ 1≤ε*2^(n+1) ∧
      BarrierLink.UpperCount hc d e K (1+ε) (502*((j+1)*(n+1))) ∧
      ∃ b c k w, 2*b=L ∧ b+c=1 ∧ 1≤k ∧ (j+1)*(n+1)≤8388608*k ∧ Valid design w ∧
        ∃ g : Medium (fun _ => 1) w w b c d e K, Selected k (1+ε) (physicalMean g hc) := by
  obtain ⟨j,n,h,x,v,y,z,_⟩ := BarrierLink.full hc pd pe sel lo hi left right kp p u band
  obtain ⟨b,c,k,w,F,l,a,i,t,q,⟨g,s⟩,r⟩ := small design hc lo hi left right kp p u band h v
  exact ⟨j,n,h,x,v,y,z,b,c,k,w,l,a,i,t,q,g,canonicalList g s r⟩

#print axioms small
#print axioms full
end SoftBarrier
