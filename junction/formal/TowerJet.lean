import TowerProduct
import MomentsRenewal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Moments
namespace Tower
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {F : Nat → R → R} {b : Nat → R} {δ c t x : R} {d k i : Nat}
def Valid (F : Nat → R → R) (k : Nat) := ∀ i, i<k → Der (F i) (F (i+1))
def line (t c : R) (F : Nat → R → R) : Nat → R → R
  | 0,x => (x+t)*F 0 x*c
  | j+1,x => ((x+t)*F (j+1) x+((j+1:Nat):R)*F j x)*c

def applyLines (b : Nat → R) (δ : R) (F : Nat → R → R) : Nat → Nat → R → R
  | 0 => F
  | d+1 => line (b d) (b d+δ)⁻¹ (applyLines b δ F d)

def one : Nat → R → R
  | 0,_ => 1
  | _+1,_ => 0

def jet (b : Nat → R) (δ : R) (d : Nat) := applyLines b δ one d

theorem value (d : Nat) : applyLines b δ F d 0 x=product b δ d x*F 0 x := by
  induction d with
  | zero => simp only [applyLines,product];grind
  | succ d ih => rw [applyLines,line,product,ih];grind

theorem base (d : Nat) : jet b δ d 0 x=product b δ d x := by
  rw [jet,value,one];grind

theorem lineValid (t c : R) (h : Valid F k) : Valid (line t c F) k := by
  intro i hi
  have v := ((Der.id.add (Der.const t)).mul (h i hi))
  cases i with
  | zero =>
    apply (v.mul (Der.const c)).eq
    intro x
    rw [line,Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  | succ i =>
    apply ((v.add ((Der.const ((i+1:Nat):R)).mul (h i (by omega)))).mul (Der.const c)).eq
    intro x
    rw [line,Semiring.natCast_succ (i+1)]
    grind

theorem Valid.lines (h : Valid F k) (d : Nat) : Valid (applyLines b δ F d) k := by
  induction d with
  | zero => exact h
  | succ d ih => exact lineValid _ _ ih

theorem jetValid (k : Nat) : Valid (jet b δ d) k := by
  apply Valid.lines
  intro i _
  cases i with
  | zero => exact Der.const 1
  | succ => exact Der.const 0

theorem zeros (q : ∀ j, 0<j → j≤i → F j x=0) (d : Nat) :
    applyLines b δ F d i x=jet b δ d i x*F 0 x := by
  induction d generalizing i with
  | zero =>
    cases i with
    | zero => simp only [jet,applyLines,one];grind
    | succ i => simp only [jet,applyLines,one,q (i+1) (by omega) (by omega)];grind
  | succ d ih =>
    cases i with
    | zero => rw [value,base]
    | succ i =>
      rw [jet,applyLines,applyLines,line,line,ih q,ih (i:=i) (fun j u v => q j u (by omega))]
      unfold jet
      grind
#print axioms zeros
end Tower
