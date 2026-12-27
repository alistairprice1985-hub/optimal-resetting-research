import DiskLocal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {P Q : Nat → Plane R} {m : Nat} {F : Plane R}

/-- On the coordinate plane, the successive complex Taylor remainders
    R_j=P_j+iQ_j satisfy R_j(z)=R_j(c)+(z-c)R_{j+1}(z). -/
def Step (P Q : Nat → Plane R) (x y : R) (j : Nat) (i k : R) :=
  P j i k = P j x y + (i-x)*P (j+1) i k - (k-y)*Q (j+1) i k ∧
  Q j i k = Q j x y + (i-x)*Q (j+1) i k + (k-y)*P (j+1) i k

structure Ladder (P Q : Nat → Plane R) (x y : R) (m : Nat) : Prop where
  step : ∀ j, j < m+3 → Near x y (Step P Q x y j)
  last : Near x y (fun i k => Cont (P (m+3)) i k ∧ Cont (Q (m+3)) i k)
  zero : ∀ j, j < m → P j x y = 0 ∧ Q j x y = 0

def Series (F : Plane R) (x y : R) (m : Nat) :=
  ∃ P Q, Ladder P Q x y m ∧ Near x y (fun i k => F i k = norm (P 0) (Q 0) i k)

theorem Ladder.cont (l : Ladder P Q x y m) (j : Nat) (s : j ≤ m+3) :
    Near x y (fun i k => Cont (P j) i k ∧ Cont (Q j) i k) := by
  generalize v : m+3-j = t
  induction t generalizing j with
  | zero => rw [show j=m+3 by omega]; exact l.last
  | succ t ih =>
    apply ((l.step j (by omega)).open.and (ih (j+1) (by omega) (by omega))).imp
    intro i k e
    have a := Cont.real (x:=i) (y:=k) |>.sub (Cont.const x)
    have b := Cont.imag (x:=i) (y:=k) |>.sub (Cont.const y)
    have p := e.2.1
    have q := e.2.2
    exact ⟨(((Cont.const _).add (a.mul p)).sub (b.mul q)).localEq
      (e.1.imp (fun _ _ v => v.1.symm)),
      (((Cont.const _).add (a.mul q)).add (b.mul p)).localEq (e.1.imp (fun _ _ v => v.2.symm))⟩

theorem Ladder.divide (l : Ladder P Q x y m) (j : Nat) (s : j ≤ m) :
    Near x y (fun i k => norm (P 0) (Q 0) i k = ((i-x)^2+(k-y)^2)^j * norm (P j) (Q j) i k) := by
  induction j with
  | zero =>
    apply Near.all
    intro i k
    rw [Semiring.pow_zero]; grind
  | succ j ih =>
    apply ((ih (by omega)).and (l.step j (by omega))).imp
    intro i k v
    obtain ⟨p,q⟩ := l.zero j s
    obtain ⟨a,b⟩ := v.2
    have t : norm (P j) (Q j) i k = ((i-x)^2+(k-y)^2)*norm (P (j+1)) (Q (j+1)) i k := by
      unfold norm
      rw [a,b,p,q]
      grind
    rw [v.1,t,Semiring.pow_succ]
    grind

/- Restrict a locally bounded scalar function to a coordinate line
    and extend the restriction to a globally bounded remainder. -/
open Classical in
theorem restrict (h : Cont F x y) (dir : Bool) :
    ∃ δ, 0 < δ ∧ ∃ u : Fn R, Bdd u ∧ ∀ t, -δ < t → t < δ →
      u 0 t = (if dir then F (x+t) y else F x (y+t)) := by
  obtain ⟨a,p,l,r⟩ := bound (F x y)
  obtain ⟨d,q,k⟩ := (h.lower l).and (h.upper r)
  let U := fun t => if dir then F (x+t) y else F x (y+t)
  let W := fun (_ t : R) => if -d < t ∧ t < d then U t else 0
  refine ⟨d,q,W,⟨a,p,?_⟩,fun t i j => if_pos ⟨i,j⟩⟩
  intro s t _ _ _ _
  unfold W
  split
  · rename_i e
    unfold U
    split
    · have := k (x+t) y (by unfold Close; grind) (center q y); grind
    have := k x (y+t) (center q x) (by unfold Close; grind); grind
  grind

#print axioms Ladder.divide

end DiskProof
