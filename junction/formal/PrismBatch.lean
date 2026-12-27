import PrismSupply
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : Bridge.C R}
variable  {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → Bridge.C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {s' g' h' l' x' y' : Map R}
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

variable {J₀ G₀ D₀ F₀ C₀ Y₁ : Table R}
open Witness

theorem twinInit (hs : 0<s) (h : 1024000*s=1)
    (p : Tame (scaled s 1 S₀) (N+1)) (q : Tame (scaled s 1 U₀) N)
    (n : 1≤N) (w : 131072≤B) (u : ArmAt Y₀ s)
    (t : ∀ i,0≤D₀ i s ∧ s^i*D₀ i s≤x) (a : 0<α) (e : α≤1)
    (b : 0<β) (d : β*x≤1) :
    Small (scaled s 1 (twin α β S₀ U₀ D₀ Y₀)) 1 B := by
  have z := (p.stable.cut (show 1≤N+1 by omega)).forward (slowSize hs b d t 1)
  have y : Small (scaled s α Y₀) 1 16384 := by
    intro i hi
    exact (((u.bound h) i (by omega)).reduce (le_of_lt a) e).rewrite (by
      unfold Witness.scaled; grind) rfl
  have g := (q.stable.cut n).forward y
  rw [twinScale]
  exact fun i hi => ((z i hi).add (g i hi)).up (by grind)

theorem twinImpossible (hs : 0<s)
    (p : Tame (scaled s 1 S₀) (N+1)) (q : Tame (scaled s 1 U₀) N)
    (t : ∀ i,0≤D₀ i s ∧ s^i*D₀ i s≤x) (a : 0<α) (b : 0<β)
    (probe : ∀ i,Probe Y₀ i s X) (l : 0≤L) (v : 1≤2*α*(1+L))
    (y : 2048*s*X*B*(1+L)<2^N)
    (u : Witness.Equation S₀ (twin α β S₀ U₀ D₀ Y₀) J₀ G₀ s B N)
    (j : Small (scaled s 1 J₀) N B) (g : Small (scaled s 1 G₀) N B) :
    False := by
  have e := (u.solve p.stable j g).cut (show N≤N+2 by omega)
  rw [twinScale] at e
  have k : Tame (scaled s 1 S₀) N := by
    obtain ⟨f,r,h⟩ := p.tail
    exact ⟨p.value,f,fun _ h => r _ (by omega),fun _ i => h _ (by omega)⟩
  have i := (joint k q (g₁:=scaled s β D₀)
    (fun i _ => mul_nonneg (mul_nonneg (le_of_lt b) (High.pow_nn (by grind) _)) (t i).1)
    (fun i _ => probeNN hs a (probe i)) e).2
  exact probeContradiction (probe _) hs a v l ((i N (le_refl _)).up (by grind)) y

#print axioms twinImpossible

end Prism
