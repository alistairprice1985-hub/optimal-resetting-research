import BandSpace
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {T : Type} {l : Law T R (fun _ => True)} {X : T → R}
variable {m a b x y d : R} {f g h : T → R}

open Classical in
noncomputable def ind (x y : R) : R := if x ≤ y then 1 else 0

noncomputable def grid (d : R) : Nat → R → R → R
  | 0 => fun _ _ => 0
  | n+1 => fun x y => grid d n x y+d*ind (((n+1:Nat):R)*d) x*ind (((n+1:Nat):R)*d) y

theorem accuracy (hd : 0 ≤ d) (_hx : 0 ≤ x) (_hy : 0 ≤ y) (n : Nat) :
    (n:R)*d ≤ low x y → grid d n x y=(n:R)*d := by
  induction n with
  | zero => simp only [Semiring.natCast_zero,grid]; grind
  | succ n ih =>
    intro l
    rw [Semiring.natCast_succ] at l
    have sm : (n:R)*d ≤ low x y := by grind
    simp only [grid,ih sm,Semiring.natCast_succ]
    have p : ((n:R)+1)*d ≤ x := le_trans l (by unfold low; split <;> grind)
    have q : ((n:R)+1)*d ≤ y := le_trans l (by unfold low; split <;> grind)
    unfold ind
    rw [if_pos p,if_pos q]
    grind

theorem approx (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : Nat) :
    low x y ≤ (n:R)*d → -d ≤ low x y-grid d n x y ∧ low x y-grid d n x y ≤ d := by
  induction n with
  | zero =>
    simp only [Semiring.natCast_zero,grid]
    unfold low
    split <;> grind
  | succ n ih =>
    intro l
    by_cases e : ((n+1:Nat):R)*d ≤ low x y
    · rw [accuracy hd hx hy _ e]; grind
    have a : ind (((n+1:Nat):R)*d) x=0 ∨ ind (((n+1:Nat):R)*d) y=0 := by
      unfold low at e; unfold ind
      split <;> split <;> grind
    have z : grid d (n+1) x y=grid d n x y := by rw [grid]; grind
    rw [z]
    by_cases m : low x y ≤ (n:R)*d
    · exact ih m
    rw [accuracy hd hx hy _ (by grind)]
    rw [Semiring.natCast_succ] at l
    grind

def applyK (l : Law T R (fun _ => True)) (X : T → R) (k : R → R → R) (f : T → R) :=
  fun t => l.I (fun s => k (X t) (X s)*f s)

def pair (l : Law T R (fun _ => True)) (f g : T → R) := l.I (fun t => f t*g t)

namespace Space
variable (p : Space l X) {n : Nat}
include p

theorem mark (x : R) : l.ok (fun t => ind x (X t)) := by
  apply p.inc
  intro t s h
  unfold ind
  split <;> split <;> grind

theorem row (d x : R) (n : Nat) : l.ok (fun t => grid d n x (X t)) := by
  induction n with
  | zero => exact l.constant _
  | succ n ih =>
    simp only [grid]
    exact l.add _ _ ih (l.mul _ _ (l.constant _) (p.mark _))

theorem action (d : R) (n : Nat) (u : l.ok f) (t : T) :
    applyK l X (grid d (n+1)) f t=applyK l X (grid d n) f t+
      d*ind (((n+1:Nat):R)*d) (X t)*pair l (fun i => ind (((n+1:Nat):R)*d) (X i)) f := by
  unfold applyK pair
  simp only [grid,show ∀ a b c : R, (a+b)*c=a*c+b*c by intros; grind]
  let z := ((n+1:Nat):R)*d
  rw [l.sum _ _ (l.mul _ _ (p.row d _ n) u)
    (l.mul _ _ (l.mul _ _ (l.constant _) (p.mark z)) u)]
  have e : (fun i => d*ind z (X t)*ind z (X i)*f i)=
      (fun i => d*ind z (X t)*(ind z (X i)*f i)) := by funext i; grind
  rw [e,l.factor _ _ (l.mul _ _ (p.mark z) u)]

theorem map (d : R) (n : Nat) (u : l.ok f) : l.ok (applyK l X (grid d n) f) := by
  induction n with
  | zero =>
    have z : applyK l X (grid d 0) f=(fun _ => l.I (fun _ => 0)) := by
      funext t
      unfold applyK
      congr 1
      funext s
      rw [grid]; grind
    rw [z]
    exact l.constant _
  | succ n ih =>
    rw [funext (p.action d n u)]
    exact l.add _ _ ih (l.mul _ _ (l.mul _ _ (l.constant _) (p.mark _)) (l.constant _))

theorem step (d : R) (n : Nat) (u : l.ok f) (v : l.ok g) :
    let j := fun i => ind (((n+1:Nat):R)*d) (X i)
    pair l f (applyK l X (grid d (n+1)) g)=pair l f (applyK l X (grid d n) g)+
      d*pair l j f*pair l j g := by
  intro j
  rw [funext (p.action d n v)]
  have e := l.mul _ _ u (p.map d n v)
  have q := l.mul _ _ (p.mark (((n+1:Nat):R)*d)) u
  let k := applyK l X (grid d n) g
  change l.I (fun i => f i*(k i+d*j i*pair l j g))=_
  rw [show (fun i => f i*(k i+d*j i*pair l j g))=
      (fun i => f i*k i+(d*pair l j g)*(j i*f i)) by funext i; grind]
  rw [l.sum _ _ e (l.mul _ _ (l.constant _) q),l.factor _ _ q]
  simp only [pair,j]
  grind

#print axioms step
end Space
end Band
