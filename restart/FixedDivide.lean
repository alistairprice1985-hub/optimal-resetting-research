import FixedBound
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}

def Nodes (xs : List R) := ∀ t ∈ xs, 1 ≤ 2*t ∧ t ≤ 1

def roots : List R → R → R
  | [], _ => 1
  | t::ts,x => (1-t⁻¹*x)*roots ts x

variable {xs : List R}

theorem node (h : 1 ≤ 2*x) : 0 < x ∧ 0 < x⁻¹ ∧ x⁻¹ ≤ 2 := by
  have p : 0 < x := by grind
  exact ⟨p,inv_pos_iff.mpr p,(mul_le_mul_iff_of_pos_right p).mp (by
    rw [Field.inv_mul_cancel (show x ≠ 0 by grind)]; exact h)⟩

theorem rootBound (h : Nodes xs) : Bound xs.length ((3:R)^xs.length) (roots xs) := by
  induction xs with
  | nil => exact ⟨1,by rw [List.length_nil]; grind,by rw [List.length_nil]; grind,fun _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨_,p,q⟩ := node (h a (by simp)).1
    have e := ih (fun t i => h t (by simp [i]))
    have u := Universal.times e (x:=-a⁻¹) (X:=2) (by grind) (by grind)
    have id : roots (a::xs) = fun x => roots xs x+x*(-a⁻¹*roots xs x) := by
      funext x; rw [roots]; grind
    rw [id,List.length_cons,Semiring.pow_succ]
    exact mono (plus (liftB e) (shift (bpos u) u)) (by grind)

theorem root0 (xs : List R) : roots xs 0 = 1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [roots,ih]; grind

theorem rootEq (h : Nodes xs) (x : R) : roots xs x = 0 ↔ x ∈ xs := by
  induction xs with
  | nil => simp only [roots,List.not_mem_nil]; grind
  | cons a xs ih =>
    have p := (node (h a (by simp)).1).1
    have inv := Field.inv_mul_cancel (show a ≠ 0 by grind)
    have t := ih (fun z i => h z (by simp [i]))
    rw [roots,List.mem_cons,←t]
    constructor
    · intro j
      by_cases k : 1-a⁻¹*x=0
      · left; have := congrArg (· * a) k; have := congrArg (· * x) inv; grind
      exact Or.inr (Minimal.cancel k j)
    · intro j; rcases j with rfl|j
      · rw [inv]; grind
      rw [j]; grind

theorem linearDiv (h : Bound d B f) (l : -1 ≤ a) (u : a ≤ 1) :
    ∃ q, Bound d (((d:R)+1)*B) q ∧ ∀ x, f x=f a+(x-a)*q x := by
  induction d generalizing f with
  | zero =>
    obtain ⟨c,v,w,e⟩ := h
    exact ⟨_,zeroB 0 (by rw [Semiring.natCast_zero]; grind),fun x => by rw [e x,e a]; grind⟩
  | succ d ih =>
    obtain ⟨c,g,v,w,hg,e⟩ := h
    obtain ⟨q,b,eq⟩ := ih hg
    have t := atUnit hg l u
    have := bpos hg
    refine ⟨fun x => g a+x*q x,⟨_,_,?_,?_,mono b ?_,fun _ => rfl⟩,?_⟩
    · rw [Semiring.natCast_succ]; grind
    · rw [Semiring.natCast_succ]; grind
    · rw [Semiring.natCast_succ]; grind
    intro x
    rw [e x,e a,eq x]
    grind

def cost (R : Type) [Field R] (m : Nat) : Nat → R
  | 0 => (m:R)+1
  | n+1 => cost R m n + ((m:R)+1)*cost R m n*(3:R)^n

theorem power3 (n : Nat) : (1:R) ≤ 3^n := by
  induction n with
  | zero => grind
  | succ n ih => rw [Semiring.pow_succ]; grind

theorem costPos (m n : Nat) : 0 < cost R m n := by
  have p : 0 < (m:R)+1 := by have := natpos (R:=R) m; grind
  induction n with
  | zero => exact p
  | succ n ih =>
    have := mul_le_mul_of_nonneg_left (power3 (R:=R) n) (le_of_lt (mul_pos p ih))
    have := mul_pos p ih
    rw [cost]; grind

theorem division (h : Bound m B f) (t : Nodes xs) :
    ∃ p q, Bound xs.length (cost R m xs.length*B) p ∧
      Bound m (cost R m xs.length*B) q ∧
      ∀ x, f x=p x+x*roots xs x*q x := by
  induction xs with
  | nil =>
    obtain ⟨q,b,e⟩ := linearDiv h (a:=0) (by grind) (by grind)
    have u := atUnit h (x:=0) (by grind) (by grind)
    have v : ((m:R)+1)*B ≤ cost R m 0*B := by
      have := bpos b
      rw [cost]
      grind
    exact ⟨_,_,mono (Universal.constant 0 u.1 u.2) v,mono b v,fun x => by rw [roots,e x]; grind⟩
  | cons a xs ih =>
    have s : Nodes xs := fun z i => t z (by simp [i])
    obtain ⟨p,q,hp,hq,e⟩ := ih s
    obtain ⟨l,u⟩ := t a (by simp)
    have ap : 0 < a := by grind
    obtain ⟨g,b,j⟩ := linearDiv hq (a:=a) (by grind) u
    have y := atUnit hq (x:=a) (by grind) u
    have k := Universal.times (rootBound s) y.1 y.2
    have w := Universal.times b (X:=1) (x:=-a) (by grind) (by grind)
    have inv := Field.inv_mul_cancel (show a ≠ 0 by grind)
    refine ⟨_,_,mono (plus (liftB hp) (shift (bpos k) k)) ?_,mono w ?_,?_⟩
    · rw [List.length_cons,cost]; grind
    · have := mul_le_mul_of_nonneg_left (power3 (R:=R) xs.length) (bpos b)
      have := bpos hp
      rw [List.length_cons,cost]; grind
    intro x
    rw [roots,e x,j x]
    have := congrArg (· * (x*x*roots xs x*g x)) inv
    grind
end Fixed
