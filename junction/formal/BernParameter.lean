import BernSmooth
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.RI
namespace Bern
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {s t x y a b c e d X K h : R} {w v : R → R} {f g : Nat → R}

open Brouwer
variable {A : (Nat → R) → Prop} {W : (Nat → R) → R → R}
  {F : (Nat → R) → Nat → R}

def UniformOn (m : Nat) (A : (Nat → R) → Prop) (X : R) (W : (Nat → R) → R → R) :=
  ∀ p, A p → ∀ e, 0<e → ∃ d, 0<d ∧ ∀ q, A q → Near m d p q →
    ∀ x, Inside X x → -e≤W p x-W q x ∧ W p x-W q x≤e

theorem UniformOn.scalar (p : UniformOn m A X W) (l : Inside X x) :
    Scalar m A (fun u => W u x) := by
  intro u a e b
  obtain ⟨d,h,v⟩ := p u a e b
  exact ⟨d,h,fun q t r => v q t r x l⟩

theorem finite (s : ∀ i, i<n → Scalar m A (fun u => F u i)) :
    ∀ p, A p → ∀ e, 0<e → ∃ d, 0<d ∧ ∀ q, A q → Near m d p q → Near n e (F p) (F q) := by
  intro p a e b
  induction n with
  | zero => exact ⟨e,b,by intro q t r i k; omega⟩
  | succ n ih =>
    obtain ⟨d,h,v⟩ := ih (fun i l => s i (by omega))
    obtain ⟨c,u,w⟩ := s n (by omega) p a e b
    obtain ⟨r,rp,l,j⟩ := smaller h u
    refine ⟨r,rp,?_⟩
    intro q t f i k
    by_cases g : i=n
    · subst i; exact w q t (f.mono (le_of_lt j))
    exact v q t (f.mono (le_of_lt l)) i (by omega)

theorem curve (hx : 0<X) (s : ∀ i, i≤n → Scalar m A (fun u => F u i)) :
    UniformOn m A X (fun p x => B (F p) n (X⁻¹*x)) := by
  intro p a e b
  obtain ⟨d,h,v⟩ := finite (F:=F) (n:=n+1) (fun i l => s i (by omega)) p a e b
  refine ⟨d,h,?_⟩
  intro q t r x l
  have y := unit hx l
  exact uniform y.1 y.2 (fun i j => v q t r i (by omega))

theorem speed (hx : 0<X)
    (s : ∀ x, Inside X x → Scalar m A (fun u => I (W u) x)) (n : Nat) :
    UniformOn m A X (fun u => smooth n X (W u)) := by
  let c := ((n+1:Nat):R)*X⁻¹
  let F := fun u i => c*diff (data n X (W u)) i
  have l : ∀ i, i≤n → Scalar m A (fun u => F u i) := by
    intro i j
    have a := s _ (point_range hx (n:=n) (i:=i+1) (by omega))
    have b := s _ (point_range hx (n:=n) (i:=i) (by omega))
    exact (Scalar.const c).mul (a.sub b)
  have eq : (fun u => smooth n X (W u))=(fun p x => B (F p) n (X⁻¹*x)) := by
    funext u x
    change c*B (diff (data n X (W u))) n (X⁻¹*x) = _
    have w := linear (diff (data n X (W u))) (fun _ => 0) n (X⁻¹*x) c 0
    simp only [Semiring.zero_mul,Semiring.add_zero] at w
    exact w.symm
  rw [eq]
  exact curve hx l

theorem integral (hx : 0<X) (p : ∀ u, A u → Segment (W u) X K)
    (s : ∀ x, Inside X x → Scalar m A (fun u => I (W u) x)) (n : Nat) :
    UniformOn m A X (fun u => I (smooth n X (W u))) := by
  have h := curve (F:=fun u => data n X (W u)) (n:=n+1) hx
    (fun i j => s _ (point_range hx j))
  intro u a e b
  obtain ⟨d,t,v⟩ := h u a e b
  refine ⟨d,t,?_⟩
  intro q g r x l
  dsimp only
  rw [primitive (p u a) n l,primitive (p q g) n l]
  exact v q g r x l

#print axioms speed
#print axioms integral
end Bern

