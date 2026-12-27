import BoundaryFamily
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI
namespace Boundary
open Bern Brouwer
variable {w v : R → R}

/-- A choice of monotone cutoffs. The first argument is the outer radius. -/
structure Transition (G : R → R → R) : Prop where
  ordered : ∀ a,0<a → ∀ x y,x≤y → G a x≤G a y
  range : ∀ a,0<a → ∀ x,0≤G a x ∧ G a x≤1
  zero : ∀ a,0<a → ∀ x,2*x≤a → G a x=0
  one : ∀ a,0<a → ∀ x,a≤x → G a x=1

def cut (G : R → R → R) (a : R) (w : R → R) := fun x=>1+G a x*(w x-1)

variable {χ : R → R → R}
theorem Transition.reg (p : Transition χ) (j : 0<a) (X : R) : Reg X (χ a) :=
  ofBV (BV.mono (fun x y _ l _=>p.ordered a j x y l))

theorem Transition.seg (p : Transition χ) (j : 0<a) (s : Segment w X K) :
    Segment (cut χ a w) X K := by
  have f : Reg X (cut χ a w):=(regularC 1).add
    ((p.reg j X).mul (s.speed.variation.sub (regularC 1)))
  refine ⟨s.complete,s.len,⟨f,?_⟩,?_⟩
  · intro x l
    have :=mul_nonneg (p.range _ j x).1 (show 0≤w x-1 by have :=s.speed.floor x l;grind)
    unfold cut;grind
  intro x l
  have := mul_le_mul_of_nonneg_right (p.range _ j x).2 (show 0≤w x-1 by
    have := s.speed.floor x l;grind)
  have :=s.upper _ l
  unfold cut;grind

theorem Transition.near (p : Transition χ) (j : 0<a) (s : Segment w X K)
    (fit : a*K≤e) : nearWeight X e w (cut χ a w) := by
  let v:=cut χ a w
  have t:=p.seg j s
  have hc:=s.complete
  have h (u) (l : Inside X u) (y : u≤a) :
      -e≤I w u-I v u ∧ I w u-I v u≤e := by
    have r:=Bern.increments s (le_refl _) l.1 l.2
    have z:=Bern.increments t (le_refl _) l.1 l.2
    rw [s.speed.variation.zero hc (le_of_lt s.len)] at r
    rw [t.speed.variation.zero hc (le_of_lt t.len)] at z
    have :=mul_le_mul_of_nonneg_right y (le_of_lt s.bound)
    have :=l.1
    unfold v;grind
  intro x l
  by_cases f : x≤a
  · exact h x l f
  have g:=h a ⟨le_of_lt j,by have :=l.2;grind⟩ (le_refl _)
  have q:=(Pr.primitive s.speed.variation hc).delta (Pr.primitive t.speed.variation hc) hc
    (le_of_lt j) (show a≤x by grind) l.2 (by
      intro y b _
      unfold cut
      rw [p.one a j y (le_of_lt b)];grind)
  unfold v at g;grind

#print axioms Transition.near
end Boundary

end Optical.Taper
