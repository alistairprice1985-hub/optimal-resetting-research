import BridgeBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open YLow
variable {x y : Jet R} {m : Nat → R → R} {q : High.Block R}

def Touch (r : R) (x y : Jet R) :=
  ∃ f g df dg : R → R, Moments.Der f df ∧ Moments.Der g dg ∧
    f r=x.v ∧ g r=y.v ∧ df r=x.d ∧ dg r=y.d ∧
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ f r=(a+r*b)*g r ∧
      ∀ s, 0 < s → f s ≤ (a+s*b)*g s

theorem Touch.energy (h : Touch r x y) (p : 0 < r) : High.Energy r x y := by
  obtain ⟨_,_,_,_,e,f,g,l,k,n,_,_,u,v,z,q⟩ := h
  exact High.energyTouch p e f g l k n u v z q

def Segment (r a : R) (q : High.Block R) :=
  (0 < q.S.v ∧ 0 ≤ q.S.d ∧ r*q.S.d=a*q.S.v ∧
    Touch r q.C q.S ∧ Touch r q.D q.S ∧ Touch r q.E q.C) ∨
  (a=0 ∧ q=High.empty R)

theorem Segment.valid (h : Segment r a q) (p : 0 < r) : High.Valid r a q := by
  rcases h with ⟨s,t,e,x,y,z⟩|v
  · have nn := mul_nonneg (le_of_lt p) t
    have v : 0 ≤ a := (mul_le_mul_iff_of_pos_right s).mp (by rw [←e]; grind)
    exact Or.inl ⟨s,v,e,x.energy p,y.energy p,z.energy p⟩
  exact Or.inr v

def jet (m : Nat → R → R) (r : R) : Jet R := ⟨m 0 r,-m 1 r,2*m 2 r⟩

def Admittance (r : R) (x : Jet R) := ∃ μ v, High.Mixture r μ v x

structure RealData (m : Nat → R → R) (r b : R) : Prop where
  formula : ∃ a d u v P x y, Segment r a u ∧ Segment r d v ∧ b=a+d ∧
    0 < P.v ∧ (High.fullC u v).v=1+r*P.v ∧ (High.fullC u v).d=P.v+r*P.d ∧
    Admittance r x ∧ Admittance r y ∧
    jet m r = YLow.mean r P (High.fullS u v) (High.via u v) (High.both u v) x y

theorem RealData.transfer (a : RealData m r b) (p : 0 < r) :
    High.Transfer r b (jet m r) := by
  obtain ⟨_,_,_,_,_,_,_,u,v,e,w,s,t,⟨_,_,l⟩,⟨_,_,h⟩,g⟩ := a.formula
  exact ⟨_,_,_,_,_,_,_,u.valid p,v.valid p,e,w,s,t,l.spectral p,h.spectral p,g⟩

#print axioms RealData.transfer

end Bridge
