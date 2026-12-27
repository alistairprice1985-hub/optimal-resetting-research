import ArmAbsReport
import RadiantMain
import JunctionLinkZero
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open Short.Vol Short.RI YLow Prism.JunctionLink
variable {w₀ w₁ w₂ : R → R}
private theorem vanish {X₀ : R → Jet R} (p₀ : EndData 0 w₁ X₀) (hr : 0<r) :
    (X₀ r).v=0 := by
  obtain ⟨_,_,_,_,i,j⟩ := p₀.leaf r (le_of_lt hr) 1
  apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_left hr).mp <;> grind

theorem bare (hc : CompleteUnit R) (g₀ : Arbor.Medium w₀ w₁ w₂ b c 0 0 K)
    (e:Result g₀ hc f) (N:Nat) : Closed f N := by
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
  obtain ⟨M,m⟩ := Variation.table hc u.entire
  have chain : Chain M :=
    fun i=>derive hc (Variation.entire u.entire i) (m i) (m (i+1))
  obtain ⟨V,h,o⟩ := e.smooth
  have v (x:R) (p:0≤x) : M 0 x=f x := by
    rw [o x p]
    apply extendEq (chain 0) h.diff _ p
    intro y l
    have k := m 0 y (le_of_lt l)
    have t : M 0 y=A y := le_antisymm (k.2 _ (a y (le_of_lt l)).1) ((a y (le_of_lt l)).2 _ k.1)
    rw [t,eq y l,←e.positive y l,o y (le_of_lt l)];rfl
  refine ⟨M,chain,v,?_⟩
  intro n t F r
  by_cases x : 0<n
  · have w : M 1 (F 0)=0 := by simpa only [Stationary,Nat.sub_self] using r.vanish 0 0 (le_refl _) x rfl
    have low : 0<delta α 0 := mul_pos (pos _) (cast_pos _)
    have := lt_of_lt_of_le low ((m 1).low (r.range 0 x).1)
    exact False.elim (not_lt_of_ge (show M 1 (F 0)≤0 by rw [w];exact le_refl _) this)
  omega
end ArmAbs
