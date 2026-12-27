import RadiantTable
import ClearResult

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments Clear ArmAbs
namespace Radiant
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w K L X Y p q : R} {i j n : Nat}
variable {E f g A B : R → R} {α β : Nat → R}

open YLow Prism.JunctionLink
variable {w₀ w₁ w₂ : R → R}

theorem data (hc : CompleteUnit R) (g₀ : Arbor.Medium w₀ w₁ w₂ b c x y K)
    (h₁ : ∀ t,Inside x t → w₁ t=w₁ 0) (h₂ : ∀ t,Inside y t → w₂ t=w₂ 0)
    (hs : 0<x+y) :
    ∃ d : ArmAbs.Data (g₀.meanTable hc 0), (x=0 ∨ y=0 → d.p=d.q ∨ d.p= -d.q) := by
  obtain ⟨hb,hl,unit,l₁,l₂⟩ := g₀.lengths
  obtain ⟨s₀,s₁,s₂⟩ := g₀.floor
  obtain ⟨U,i⟩ := arm hc l₁ s₁ g₀.ceiling.2.1
  obtain ⟨Q,j⟩ := arm hc l₂ s₂ g₀.ceiling.2.2
  obtain ⟨C₀,S₀,X₀,Y₀,P,T,V,W,route,H⟩ := regPath hc s₀ hb hl unit
  obtain ⟨E,e₀⟩ := Switch.BM.existsExp hc
  obtain ⟨h,hp,m⟩ := DiskProof.positiveRoot hc
    (lt_of_lt_of_le zero_lt_one (s₁.floor 0 ⟨le_refl _,l₁⟩))
  obtain ⟨k,kp,n⟩ := DiskProof.positiveRoot hc
    (lt_of_lt_of_le zero_lt_one (s₂.floor 0 ⟨le_refl _,l₂⟩))
  have a := mul_nonneg (le_of_lt hp) l₁
  have d := mul_nonneg (le_of_lt kp) l₂
  have l : 0<h*x+k*y := by
    by_cases t : 0<x
    · have := mul_pos hp t;grind
    have := mul_pos kp (show 0<y by grind)
    grind
  have a₁ (z : R) := flux (z:=z) hc e₀ i l₁ hp (fun t ht => (h₁ t ht).trans m.symm)
  have a₂ (z : R) := flux (z:=z) hc e₀ j l₂ kp (fun t ht => (h₂ t ht).trans n.symm)
  obtain ⟨o,p₁,p₂⟩ := table (m:=g₀.meanTable hc 0) hc e₀ hp kp a d l
    (fun _ hz => a₁ _ hz) (fun _ hz => a₂ _ hz) (Radiant.path hc route H)
    (fun r hr => only hc s₀ i j hb hl unit (le_of_lt hr)
      ((g₀.solved hc).1.expected r hr) (positiveMean i j hc hb hl unit route H hr))
  refine ⟨o,?_⟩
  rw [p₁,p₂]
  rintro (u|u)
  · right; rw [u]; grind
  left; rw [u]; grind

theorem present (hc : CompleteUnit R) (g₀ : Arbor.Medium w₀ w₁ w₂ b c x y K)
    (h₁ : ∀ t,Inside x t → w₁ t=w₁ 0) (h₂ : ∀ t,Inside y t → w₂ t=w₂ 0)
    (hs : 0<x+y) : Nonempty (ArmAbs.Data (g₀.meanTable hc 0)) := by
  obtain ⟨o,_⟩ := data hc g₀ h₁ h₂ hs
  exact ⟨o⟩

private theorem vanish {X₀ : R → Jet R} (p₀ : EndData 0 w₁ X₀) (hr : 0<r) :
    (X₀ r).v=0 := by
  obtain ⟨_,_,_,_,i,j⟩ := p₀.leaf r (le_of_lt hr) 1
  apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_left hr).mp <;> grind

theorem increasing (hc : CompleteUnit R) (g₀ : Arbor.Medium w₀ w₁ w₂ b c 0 0 K)
    (ht : 0<t) : g₀.meanTable hc 1 t<0 := by
  obtain ⟨hb,hl,unit,l₁,l₂⟩ := g₀.lengths
  obtain ⟨s₀,s₁,s₂⟩ := g₀.floor
  obtain ⟨U,i⟩ := arm hc l₁ s₁ g₀.ceiling.2.1
  obtain ⟨Q,j⟩ := arm hc l₂ s₂ g₀.ceiling.2.2
  obtain ⟨C₀,S₀,X₀,Y₀,P,T,V,W,route,H⟩ := regPath hc s₀ hb hl unit
  obtain ⟨α,_,_,_,pos,u,_,_,_⟩ := Radiant.path hc route H
  obtain ⟨A,a⟩ := u.entire.represent hc
  have eq (x : R) (hx : 0<x) : A x=g₀.meanTable hc 0 x := by
    have h := only hc s₀ i j hb hl unit (le_of_lt hx)
      ((g₀.solved hc).1.expected x hx) (positiveMean i j hc hb hl unit route H hx)
    change _=(P x).v+(T x).v*(U x).v+((V x).v+(W x).v*(x*(U x).v))*(Q x).v at h
    rw [vanish i hx,vanish j hx] at h
    obtain ⟨z,hz,f⟩ := DiskProof.positiveRoot hc hx
    have w := u.eq a hz
    rw [f] at w
    grind
  obtain ⟨G,d⟩ := u.entire.derived.represent hc
  have p := (Prism.der (derive hc u.entire a d)).unique ((g₀.solved hc).2 1 0 (by omega)) eq ht
  rw [Semiring.natCast_succ,Semiring.natCast_zero] at p
  have low : 0<delta α 0 := mul_pos (pos _) (cast_pos _)
  have := lt_of_lt_of_le low (d.low (le_of_lt ht))
  grind

#print axioms data
#print axioms increasing
end Radiant

