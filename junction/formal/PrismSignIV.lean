import ArborCertified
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
variable [Euclidean R] {δ : R} {β ν : Nat → R} {m : Nat} {B₀ : Map R}

def Keeps (f : R → R) (D : R) :=
  ∀ x,0≤x → x≤D →
    (0<f x → ∃ d,0<d ∧ ∀ y,Close x d y → 0<f y) ∧
    (f x<0 → ∃ d,0<d ∧ ∀ y,Close x d y → f y<0)

theorem Keeps.neg (q : Keeps f D) : Keeps (fun x => -f x) D := by
  intro x hx u
  constructor
  · intro h
    obtain ⟨d,v,z⟩ := (q x hx u).2 (by grind)
    exact ⟨d,v,fun y l => by have := z _ l; grind⟩
  intro h
  obtain ⟨d,v,z⟩ := (q x hx u).1 (by grind)
  exact ⟨d,v,fun y l => by have := z _ l; grind⟩

theorem Keeps.cross (q : Keeps f D) (hc : CompleteUnit R)
    (a₀ : 0≤a) (l : a<b) (u : b≤D) (v : 0<f a) (y : f b<0) :
    ∃ z,a<z ∧ z<b ∧ f z=0 := by
  let P := fun x => 0≤x ∧ a+x≤b ∧ 0<f (a+x)
  have z : P 0 := by unfold P; rw [Semiring.add_zero]; exact ⟨le_refl _,le_of_lt l,v⟩
  obtain ⟨s,m,t⟩ := High.boundedLub hc P z (show 0<b-a by grind) (by unfold P; grind)
  have i := m 0 z
  have j := t (b-a) (by unfold P; grind)
  have g := q (a+s) (by grind) (by grind)
  have e : f (a+s)=0 := by
    by_cases h : 0<f (a+s)
    · have r : a+s<b := by
        by_cases w : a+s=b
        · rw [w] at h; grind
        grind
      obtain ⟨d,p,k⟩ := g.1 h
      obtain ⟨ε,a',b',c'⟩ := smaller p (show 0<b-(a+s) by grind)
      have := m (s+ε) ⟨by grind,by grind,k _ (by unfold Close; grind)⟩
      grind
    by_cases h : f (a+s)<0
    · obtain ⟨d,p,k⟩ := g.2 h
      obtain ⟨ε,a',b',_⟩ := smaller p p
      have l := t (s-ε) (by
        intro x hx
        by_cases j : s-ε<x
        · have := m x hx
          have := k (a+x) (by unfold Close; grind)
          have := hx.2.2
          grind
        grind)
      grind
    grind
  exact ⟨_,by grind,by grind,e⟩

theorem keepsAxis (p : ∀ z,mag z≤288*δ → ∀ j,Germ j B₀ z) :
    Keeps (fun x => (B₀ (real (-x))).re) (64*δ) := by
  intro x hx u
  have l : mag (real (-x))≤288*δ := sq_le (by grind)
    (by rw [magSq,realRe,realIm]; have := mul_pos (show 0<(1:R) by grind) zero_lt_one
        have := Count.product hx hx u u; have := sq_nonneg (a:=δ); grind)
  have k := (p _ l 0).cont.here.1
  constructor
  · intro h
    obtain ⟨d,v,w⟩ := k.lower h
    exact ⟨d,v,fun y t => w (-y) 0 (by unfold Close at *; rw [realRe]; grind) (center v _)⟩
  intro h
  obtain ⟨d,v,w⟩ := k.upper h
  exact ⟨d,v,fun y t => w (-y) 0 (by unfold Close at *; rw [realRe]; grind) (center v _)⟩

#print axioms Keeps.cross

end Prism
