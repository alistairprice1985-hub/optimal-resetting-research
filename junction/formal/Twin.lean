import TwinPhysical
import TwinJoin
import SwitchBMAdd
/-!
Two strictly positive global minimizers for a Y with homogeneous but unequal
arm densities. The path has unit length and unit speed density. The two
arms have lengths 10L,L with 17/100 ≤ 4L ≤ 1. Neither the intervening
rate (18/50000000)^2 nor zero is globally optimal.

Twin.coexist supplies the actual medium and its JunctionLink.Result,
as well as a stationary peak between the two global minima.
-/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Twin
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat}

open Prism.JunctionLink

def Triple (f:R → R) :=
  ∃ g:R → R, Short.D f g ∧ ∃ x z y,
    0<x ∧ x<z ∧ z<y ∧ g x=0 ∧ g z=0 ∧ g y=0 ∧ Global f x ∧ Global f y ∧
    f x<f 0 ∧ f x<f z ∧ ∀ t, x≤t → t≤y → f t≤f z

theorem peak (hc : CompleteUnit R) (d : Short.D f g) (j : Meet f) : Triple f := by
  obtain ⟨x,y,h,a,b,e,w,o,m⟩ := j
  have i := lt_trans a b
  have l := le_of_lt h
  have k := lt_trans h i
  have r : Global f x := ⟨l,m⟩
  have s : Global f y := ⟨le_of_lt k,by rw [←e];exact m⟩
  have t := (Short.D.const 0).sub d
  obtain ⟨z,p,q,u⟩ := t.minimum hc l i
  have v : f x<f z := by have := u _ (le_of_lt a) (le_of_lt b);grind
  have p₀ : x<z := by grind
  have q₀ : z<y := by grind
  have n := lt_trans h p₀
  obtain ⟨δ,hδ,i₁,i₂⟩ := smaller (show 0<z-x by grind) (show 0<y-z by grind)
  have j : Short.Well (fun a => 0-f a) z :=
    ⟨le_of_lt n,δ,hδ,fun a _ _ _ => u a (by grind) (by grind)⟩
  have := (t.well j).2 n
  exact ⟨g,d,x,z,y,h,p₀,q₀,(d.well r.well).2 h,by grind,(d.well s.well).2 k,
    r,s,o,v,fun a ha hb => by have := u a ha hb;grind⟩

theorem coexist (hc : CompleteUnit R) :
    ∃ b p:R, b+b=1 ∧ Admissible p ∧ ∃ f, Physical hc b p f ∧ Meet f ∧ Triple f := by
  obtain ⟨E,e₀⟩ := Switch.BM.existsExp hc
  obtain ⟨b,u⟩ : ∃ b:R, b+b=1 := ⟨1/2, by have := divSolve (show (0:R)<2 by grind) 1;grind⟩
  obtain ⟨C₀,S₀,X₀,Y₀,P₀,T₀,V₀,W₀,d⟩ := Robust.route hc (by grind : 0<b) (le_refl _) u
  have solve (p:R) : ∃ f:R → R, Admissible p → Physical hc b p f ∧
      Data E (fun v => (P₀ (rate v)).v) (fun v => (T₀ (rate v)).v)
        (fun v => 2*(V₀ (rate v)).v) (fun v => 4*(W₀ (rate v)).v) p f := by
    by_cases h : Admissible p
    · obtain ⟨f,t⟩ := physical e₀ d h
      exact ⟨f,fun _ => t⟩
    exact ⟨fun _ => 0,fun j => False.elim (h j)⟩
  let Φ := fun p => Classical.choose (solve p)
  obtain ⟨p,j,k⟩ := join (Φ:=Φ) hc e₀ (panel d)
    (fun p j => (Classical.choose_spec (solve p) j).2)
  obtain ⟨s,t⟩ := Classical.choose_spec (solve p) j
  obtain ⟨g,w⟩ := t.smooth
  exact ⟨b,p,u,j,Φ p,s,k,peak hc w k⟩
#print axioms peak
#print axioms coexist
end Twin
