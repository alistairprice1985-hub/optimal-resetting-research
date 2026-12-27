import PhysPair
import VolODE
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s t a b m L K : R} {f g u v w : R → R}

/-- Two starting conditions of the same equation on the segment. -/
structure Fund (w : R → R) (L r : R) where
  C : Test R
  S : Test R
  cp : R → R
  sp : R → R
  cpp : R → R
  spp : R → R
  dc : D C.val cp
  ds : D S.val sp
  ddc : D cp cpp
  dds : D sp spp
  cz : C.val 0=1
  sz : S.val 0=0
  cpz : cp 0=0
  spz : sp 0=1
  osc : ∀ x, Inside L x → cpp x=r*w x*C.val x
  oss : ∀ x, Inside L x → spp x=r*w x*S.val x
  last : 0 < sp L

namespace Fund

theorem make {C S : R → R → R} (hc : CompleteUnit R) (hl : 0 < L)
    (p : Transfer L w C S) (hr : 0 ≤ r) :
    ∃ q : Fund w L r, q.C.val=C r ∧ q.S.val=S r := by
  obtain ⟨cp,cpp,dc,ddc,cz,cpz,osc⟩ := p.cos r hr
  obtain ⟨sp,spp,ds,dds,sz,spz,oss⟩ := p.sin r hr
  have nn := (p.pair hc hl).sin.sign r hr
  have t := rise hc dds (le_refl 0) (le_of_lt hl) (by
    intro x l h
    rw [oss _ ⟨l,h⟩]
    exact mul_nonneg (mul_nonneg hr (le_trans zero_le_one (p.speed.floor x ⟨l,h⟩)))
      (nn x ⟨l,h⟩))
  exact ⟨⟨⟨C r,_,dc⟩,⟨S r,_,ds⟩,cp,sp,cpp,spp,dc,ds,ddc,dds,
    cz,sz,cpz,spz,osc,oss,by grind⟩,rfl,rfl⟩

variable (p : Fund w L r)

theorem wronskian (hc : CompleteUnit R) (x : R) (h : Inside L x) :
    p.C.val x*p.sp x-p.S.val x*p.cp x=1 := by
  apply sameD hc ((p.dc.mul p.dds).sub (p.ds.mul p.ddc)) (D.const 1) _ _ x h
  · rw [p.cz,p.sz,p.cpz,p.spz]
    grind
  intro y l
  rw [p.osc y l,p.oss y l]
  grind

#print axioms wronskian
end Fund
end Short.Phys
