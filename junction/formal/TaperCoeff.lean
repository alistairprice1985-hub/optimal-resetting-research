import TaperRing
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

def read (p : Nat → R) (m : Nat) (y : R) : R := (valP p m (real y)).re

theorem readZero (p : Nat → R) (y : R) : read p 0 y=0 := rfl
theorem readStep (p : Nat → R) (m : Nat) (y : R) :
    read p (m+1) y=p 0+y*read (drop p) m y := by
  unfold read
  rw [valP,addRe,mulRe,realRe,realRe,realIm]
  grind
theorem readAdd (p l : Nat → R) (m : Nat) (y : R) :
    read (fun i => p i+l i) m y=read p m y+read l m y := by
  induction m generalizing p l with
  | zero => simp only [readZero];grind
  | succ m ih =>
    simp only [readStep]
    rw [show drop (fun i => p i+l i)=(fun i => drop p i+drop l i) from rfl,ih]
    grind
theorem readScale (p : Nat → R) (m : Nat) (y b : R) :
    read (fun i => b*p i) m y=b*read p m y := by
  induction m generalizing p with
  | zero => simp only [readZero];grind
  | succ m ih =>
    simp only [readStep]
    rw [show drop (fun i => b*p i)=(fun i => b*drop p i) from rfl,ih]
    grind

theorem extend (h : stop m p) (y : R) : read p (m+1) y=read p m y := by
  induction m generalizing p with
  | zero => rw [readStep,readZero,readZero,h 0 (Nat.le_refl _)];grind
  | succ m ih =>
    rw [readStep,readStep p,ih (p:=drop p) (by intro i v;exact h _ (Nat.succ_le_succ v))]

def put (a : R) (p : Nat → R) : Nat → R
  | 0 => a
  | i+1 => p i

def cons (a x : R) (p : Nat → R) : Nat → R := fun i => put a p i+(-x)*p i
theorem consStop (h : stop m p) (a x : R) : stop (m+1) (cons a x p) := by
  intro i u
  cases i with
  | zero => omega
  | succ i => rw [cons,put,h i (by omega),h (i+1) (by omega)];grind

theorem consRead (h : stop m p) (a x y : R) :
    read (cons a x p) (m+1) y=a+(y-x)*read p m y := by
  unfold cons
  rw [readAdd,readScale,extend h,readStep,put,show drop (put a p)=p from rfl];grind

structure Edge (p : Nat → R) (C A : R) : Prop where
  init : norm (p 0-C)≤A
  diff : ∀ i,norm (p (i+1)-p i)≤A

theorem smallSum (j : norm x≤A) (s : norm y≤B) (k : norm z≤δ) :
    norm (x-z*y)≤A+δ*B := by
  have t:=normSub x (z*y)
  rw [normMul] at t
  exact le_trans t (plus j (mulWeak (normNN _) (normNN _) k s))

theorem Edge.push (p₀ : Edge p c A) (h : norm ((1-x)*c-b)≤A) (a : norm x≤δ) :
    Edge (cons c x p) b (A+δ*A) := by
  constructor
  · rw [cons,put,show c+ -x*p 0-b=((1-x)*c-b)-x*(p 0-c) by grind]
    exact smallSum h p₀.init a
  intro i
  cases i with
  | zero =>
    rw [cons,cons,put,put,show p 0+ -x*p (0+1)-(c+ -x*p 0)=
      p 0-c-x*(p (0+1)-p 0) by grind]
    exact smallSum p₀.init (p₀.diff 0) a
  | succ i =>
    rw [cons,cons,put,put,show p (i+1)+ -x*p (i+1+1)-(p i+ -x*p (i+1))=
      p (i+1)-p i-x*(p (i+1+1)-p (i+1)) by grind]
    exact smallSum (p₀.diff i) (p₀.diff (i+1)) a

theorem Edge.loose (h : Edge p c A) (e : A≤B) : Edge p c B :=
  ⟨le_trans h.init e,fun i => le_trans (h.diff i) e⟩

end Optical.Taper
