import Lattice
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

variable {u' v' z' : C R} {δ ε Δ τ α β η J A D H : R}

variable {P Q M M' : C R}

structure Fine (m : Nat) (h B γ α : R) : Prop where
  point : (m:R)*(2*γ)*(600*h*B^3)≤α
  pair : (m:R)^2*(2*γ)*(16*B)*(600*h*B^3)≤α

structure Deep (j : Nat) (x h B γ α : R) : Prop where
  point : 17*γ*x^j≤α
  pair : 2*x^j*(8*h*B)*(17*γ)≤(1-x)*α

theorem decayPow (o : 0≤x) (l : x≤1) (j : m≤N) : x^N≤x^m := by
  induction j with
  | refl => exact le_refl _
  | @step k _ ih =>
    rw [Semiring.pow_succ]
    have := mul_le_mul_of_nonneg_left l (High.pow_nn o k)
    grind

theorem deepEnough (hc : CompleteUnit R) (o : 0≤x) (l : x<1) (q : 0<h)
    (b : 1≤B) (g : 0<γ) (i : 0<α) : ∃ j, Deep j x h B γ α := by
  obtain ⟨k,v⟩ := vanishPow hc o l (show 0<17*γ by grind) i 0
  rw [Nat.zero_add] at v
  have := mul_pos (mul_pos q (show 0<B by grind)) g
  obtain ⟨n,w⟩ := vanishPow hc o l (show 0<2*(8*h*B)*(17*γ) by grind)
    (mul_pos (show 0<1-x by grind) i) k
  have := mul_le_mul_of_nonneg_left (decayPow o (le_of_lt l) (Nat.le_add_right k n)) (le_of_lt g)
  exact ⟨k+n,by constructor <;> grind⟩

theorem shrink (u : 0<t) (B : R) :
    ∃ h₀,0<h₀ ∧ ∀ h,0<h → h≤h₀ → h*B≤t := by
  by_cases b : 0<B
  · refine ⟨t*B⁻¹,mul_pos u (inv_pos_iff.mpr b),?_⟩
    intro h _ y
    have := mul_le_mul_of_nonneg_right y (le_of_lt b)
    have k := congrArg (fun x => t*x) (Field.mul_inv_cancel (show B≠0 by grind))
    grind
  refine ⟨1,zero_lt_one,?_⟩
  intro h i _
  have := mul_nonneg (le_of_lt i) (show 0≤ -B by grind)
  grind

theorem fineEnough (m n : Nat) (B γ : R) (i : 0<α) :
    ∃ h₀,0<h₀ ∧ ∀ h,0<h → h≤h₀ → h*(n:R)≤1 ∧ Fine m h B γ α := by
  obtain ⟨x,u,e⟩ := shrink (zero_lt_one (R:=R)) (n:R)
  obtain ⟨y,v,f⟩ := shrink i ((m:R)*(2*γ)*(600*B^3))
  obtain ⟨z,w,g⟩ := shrink i ((m:R)^2*(2*γ)*(16*B)*(600*B^3))
  obtain ⟨l,a,p,q⟩ := smaller u v
  obtain ⟨h,b,s,t⟩ := smaller a w
  refine ⟨h,b,?_⟩
  intro k j r
  have := f k j (by grind)
  have := g k j (by grind)
  exact ⟨e k j (by grind),by constructor <;> grind⟩

theorem initialCost (c : Clock a h n) (g : Size p m n γ) : cost p m≤2*γ := by
  apply sq_le (by have := g.pos;grind)
  have := costSq p m
  have := mul_le_mul_of_nonneg_right (show (m:R)≤3*(n:R) by
    have := c.one;have := g.width;grind) (energyNN p m)
  have := g.energy
  have := sq_nonneg (a:=γ)
  grind
#print axioms fineEnough
end Optical.Lattice
