import TaperNodes
import OpticCombine
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ U V : Nat → R}
variable {Ω : (Nat → R) → Prop} {φ ψ : (Nat → R) → R → R} {W : (Nat → R) → R}


theorem costPadded (h : stop n p) (l : n≤m) : cost p m=cost p n := by
  induction l with
  | refl => rfl
  | @step j b ih =>
    rw [(extensionP (p:=p) (n:=j) (by intro i t; exact h i (Nat.le_trans b t)) (real 0)).1,ih]

theorem readPadded (h : stop n p) (l : n≤m) (y : R) : read p m y=read p n y := by
  induction l with
  | refl => rfl
  | @step j b ih =>
    rw [extend (p:=p) (m:=j) (by intro i t; exact h i (Nat.le_trans b t)),ih]

theorem costPoint (h : stop n p) (i : Nat) : norm (p i)≤cost p n := by
  induction n generalizing p i with
  | zero => rw [h i (by omega),cost,normPos (le_refl _)]; exact le_refl _
  | succ n ih =>
    rw [cost]
    cases i with
    | zero => have := costNN (drop p) n; grind
    | succ i =>
      have := ih h.dropUp i; have := normNN (p 0)
      change norm (drop p i)≤_; grind

theorem costNegative (p : Nat → R) (n : Nat) :
    cost (fun i => -p i) n=cost p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [cost,cost,minus,show drop (fun i => -p i)=(fun i => -drop p i) from rfl,ih]

theorem normRead (p : Nat → R) (n : Nat) (h : norm y≤1) : norm (read p n y)≤cost p n := by
  induction n generalizing p with
  | zero => rw [cost,readZero,normPos (le_refl _)]; exact le_refl _
  | succ n ih =>
    rw [cost,readStep]
    have t := triangle (p 0) (y*read (drop p) n y)
    rw [normMul] at t
    have v := mulWeak (normNN _) (normNN _) h (ih (drop p))
    grind

theorem costCons (h : stop n p) (a x : R) :
    cost (cons a x p) (n+1)≤norm a+(1+norm x)*cost p n := by
  have q : cons a x p=Optical.combine (put a p) p x := by
    funext i; rw [cons,Optical.combine]; grind
  rw [q]
  have t := costCombine (put a p) p x (n+1)
  rw [show cost (put a p) (n+1)=norm a+cost p n from rfl,(extensionP h (real 0)).1] at t
  grind

def growth (δ : R) (n : Nat) := 1+2*δ*(n:R)

theorem growth_le (h : Nodes S δ τ n) : growth δ n≤2 := by
  have := h.small; unfold growth; grind

theorem growth_next (h : Nodes S δ τ (n+1)) :
    (1+δ)*growth δ n≤growth δ (n+1) := by
  have := mul_le_mul_of_nonneg_left (growth_le h.tail) h.left
  unfold growth at *
  rw [Semiring.natCast_succ]
  grind

theorem boundCons (h : stop n p) (nodes : Nodes S δ τ (n+1)) (u : norm a≤B)
    (bd : cost p n≤growth δ n*(B-norm a)) :
    cost (cons a (τ 0) p) (n+1)≤growth δ (n+1)*B := by
  have f := le_trans (costCons h a (τ 0)) (plus (le_refl _) (mulWeak
    (plus0 zero_le_one (normNN _)) (costNN _ _) (plus (le_refl _) nodes.head.2) bd))
  have d := mul_le_mul_of_nonneg_right (growth_next nodes) (show 0≤B-norm a by grind)
  have e : 1≤growth δ (n+1) := by
    have := mul_nonneg nodes.left (cast_nn (R:=R) (n+1)); unfold growth; grind
  have j := mul_le_mul_of_nonneg_right e (normNN a)
  grind

theorem Edge.offset (hp : Edge p 0 A) (s : stop n l) (u : A+2*cost l n≤B) :
    Edge (fun i => -(p i+l i)) 0 B := by
  have r (a b : R) (p : norm a≤A) (q : norm b≤2*cost l n) : norm (-(a+b))≤B := by
    rw [minus]; exact le_trans (triangle a b) (le_trans (plus p q) u)
  constructor
  · rw [show -(p 0+l 0)-0= -((p 0-0)+l 0) by grind]
    exact r _ _ hp.init (by have := costPoint s 0; have := costNN l n; grind)
  intro i
  rw [show -(p (i+1)+l (i+1))- -(p i+l i)= -((p (i+1)-p i)+(l (i+1)-l i)) by grind]
  exact r _ _ (hp.diff i) (le_trans (normSub _ _) (by
    have := costPoint s (i+1); have := costPoint s i; grind))

#print axioms boundCons
end Optical.Taper
