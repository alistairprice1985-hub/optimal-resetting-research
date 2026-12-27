import OpticSpeed
import OpticApply
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol
def coreWidth (p : Nat → R) (n : Nat) (d y t : R) (k : Nat) :=
  (grid p n).span n y t k (first p n d y)
structure Installed (p : Nat → R) (n : Nat) (d y t : R) (k : Nat)
    (B X K : R) (js : List (Tile R)) : Prop where
  plan : Plan p n d y
  certificate : Certificate p n d y t k js
  widthEq : width js=coreWidth p n d y t k
  space : 1≤X-width js
  fitted : Fitted B (X-width js) js (profile B js)
  arm : Segment (profile B js) X K
  tail : Segment (fun _ => B*1024) (X-width js) K
variable {K : R}
theorem Plan.install (m : Plan p n d y) (hc : CompleteUnit R)
    (l : 1≤t) (e : t*y=1) (k : Nat) (fit : t^k≤X) (g : 1≤B)
    (lo : 4≤B*(y^k)^2) (hi : 1024*B≤K) :
    ∃ js : List (Tile R), Installed p n d y t k B X K js := by
  obtain ⟨js,L,U,len,c,H,r,w,i,j⟩ := m.good.build hc m.yp m.yc m.start l e zero_lt_one m.startAnchor k
  rw [Semiring.one_mul] at r w j
  have a := m.length l e k
  have u := m.good.advanced k
  have v := u.rateCap (le_of_lt m.yp) m.yc
  have b : L=reference ((grid p n).exit k) n y := by
    apply cancelRight (show 0<1+((grid p n).exit k).rate n y by grind)
    rw [i,u.referenceEq (le_of_lt m.yp) m.yc]
  have h : U=(density p n d y k)⁻¹ := by
    apply cancelRight (m.endCap k).1
    rw [Field.inv_mul_cancel (by have := (m.endCap k).1;grind)]
    exact j
  rw [b,h] at H
  have o : Ordered p n d y k js := ⟨len,H⟩
  have s1 : t^k-1≤8*width js := by rw [w];exact a.1
  have s2 : width js≤t^k-1 := by rw [w];exact a.2
  have space : 1≤X-width js := by grind
  have yp : 0≤y^k := by
    have ih (j : Nat) : 0≤y^j := by
      induction j with
      | zero => rw [Semiring.pow_zero];exact zero_le_one
      | succ j ih => rw [Semiring.pow_succ];exact mul_nonneg ih (le_of_lt m.yp)
    exact ih k
  obtain ⟨wp,bp⟩ := speedProfile o.2.length c r yp g lo hi (X-width js)
  rw [show width js+(X-width js)=X by grind] at wp
  have xp : 0<X := by have := bp.length;grind
  refine ⟨js,m,?_,w,space,bp,⟨hc,xp,⟨wp.reg,fun x j => (wp.bound x j).1⟩,fun x j => (wp.bound x j).2⟩,
    ⟨hc,by grind,⟨regularC _,fun _ _ => by grind⟩,fun _ _ => by grind⟩⟩
  refine ⟨o,c,r,⟨s1,s2⟩,?_,?_⟩
  · intro w f g K L z r x a U j i w0 h q
    have dz := h.hp
    have u := tailFloor (l:=z) j zero_lt_one i (by grind) (by intro s m n;rw [w0 s m n];grind)
    exact o.low m hc q h (by grind)
  intro A B C' D L z W a U j zp zn wn small h
  apply o.high m hc h (le_of_lt zp) wn _ small
  apply m.passive zp
  have := j.passive hc zp zn
  unfold dot;dsimp;grind
#print axioms Plan.install
end Optical
