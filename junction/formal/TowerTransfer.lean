import TowerWeighted
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Moments
namespace Tower
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {F H : Nat → R → R} {b τ : Nat → R} {d k : Nat} {δ x : R}
theorem initial (s : Shape (jet b δ d) d)
    (kp : 0<k) (f : Ladder F k) (h : Ladder H k)
    (eq : ∀ x, 0<x → H 0 x=product b δ d x*F 0 x) (xp : 0<x) :
    error (jet b δ d) (ordinary H) 0 x= -(product b δ d x*F 1 x) := by
  have t := (valid h 0 kp).unique ((jetValid (b:=b) (δ:=δ) (d:=d) k 0 kp).mul (f 0 kp))
    (fun y p => by rw [ordinary,signFac,base,eq y p];grind) xp
  have l := Field.mul_inv_cancel (a:=jet b δ d 0 x) (by have := s.posAt (i:=0) (by omega) (le_of_lt xp);grind)
  rw [error,t,show ordinary H 0 x=jet b δ d 0 x * F 0 x by rw [ordinary,signFac,base,eq x xp];grind,
    ←base (b:=b) (δ:=δ) (x:=x) d,Semiring.natCast_succ,Semiring.natCast_zero]
  grind

theorem rootTransfer (s : Shape (jet b δ d) d)
    (f : Ladder F k) (h : Ladder H k)
    (eq : ∀ x, 0<x → H 0 x=product b δ d x*F 0 x) (r : Roots (Stationary F) k δ τ) :
    Roots (error (jet b δ d) (ordinary H)) k δ τ := by
  have v := unique (valid h) ((valid f).lines (b:=b) (δ:=δ) d)
    (fun x p => by rw [value,ordinary,ordinary,eq x p];grind)
  refine ⟨r.range,r.mono,?_⟩
  intro i j ij jk e
  have q := (r.range i (by omega)).1
  have a (m : Nat) (mh : m≤j-i+1) :
      ordinary H m (τ i)=jet b δ d m (τ i)*ordinary F 0 (τ i) := by
    rw [v m (by omega) _ q]
    apply zeros
    intro l lp lm
    cases l with
    | zero => omega
    | succ l =>
      have g : τ i=τ (i+l) := le_antisymm
        (r.mono i (i+l) (by omega) (by omega)) (by rw [e];exact r.mono (i+l) j (by omega) jk)
      have t := r.vanish i (i+l) (by omega) (by omega) g
      rw [show i+l-i=l by omega,Stationary] at t
      rw [ordinary,t];grind
  by_cases p : j-i<d
  · have z := Field.mul_inv_cancel (a:=jet b δ d (j-i) (τ i))
      (by have := s.posAt (i:=j-i) (by omega) (le_of_lt q);grind)
    rw [error,a (j-i+1) (le_refl _),a (j-i) (by omega)]
    grind
  rw [stop s (by omega : d≤j-i),a (j-i+1) (le_refl _),s.stop _ (by omega)]
  grind
#print axioms rootTransfer
end Tower
