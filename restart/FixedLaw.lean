import FixedCoefficients
import FixedResolvent
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
open FirstStep Transient Degree
variable {δ A r t : R}
variable {u p : Nat → R}

def law (d : Nat) (u : Nat → R) (i : Nat) :=
  center R d*(1-total (tail d) u)+(if i=0 then 0 else u i)

theorem average (d : Nat) (u v : Nat → R) (m : total (states d) v = (d:R)+1) :
    total (states d) (fun j => law d u j*v j) =
      1-total (tail d) u + total (tail d) (fun i => u i*v i) := by
  let a := center R d*(1-total (tail d) u)
  have e : (fun j => law d u j*v j) = fun j => a*v j+(if j=0 then 0 else u j)*v j := by
    funext; unfold law a; grind
  rw [e,FirstStep.plus,scale,m]
  have q : a*((d:R)+1)=1-total (tail d) u := by
    have := congrArg (· * (1-total (tail d) u)) (cen (R:=R) d).2.2
    unfold a; grind
  rw [q,split,total,if_pos rfl]
  have w : total (tail d) (fun j => (if j=0 then 0 else u j)*v j) =
      total (tail d) (fun j => u j*v j) := by
    apply congrTotal; intro j hj; rw [if_neg (by have := other.mp hj; omega)]
  rw [w]; grind

theorem norm (d : Nat) (u : Nat → R) : normalized (fun i _ => law d u i) (states d) := by
  intro t
  rw [blendTotal,average d u (fun _ => 1) (by rw [constTotal,size,Semiring.natCast_succ]; grind)]
  simp only [Semiring.mul_one]; grind

theorem weight (d : Nat) (u : Nat → R) (x : R) :
    total (states d) (fun j => law d u j*vec d x j) =
      1+total (tail d) (fun i => u i*x^i) := by
  rw [average d u _ (mass d x)]
  have q : total (tail d) (fun i => u i*vec d x i) =
      total (tail d) (fun i => u i+u i*x^i) := by
    apply congrTotal; intro j hj; rw [vec,if_neg (by have := other.mp hj; omega)]; grind
  rw [q,FirstStep.plus]; grind

theorem lawClose (h : ∀ j ∈ tail d, -B ≤ u j ∧ u j ≤ B)
    (b : 0 < B) (i : Nat) (hi : i ∈ states d) :
    -(((d:R)+1)*B) ≤ law d u i-center R d ∧ law d u i-center R d ≤ ((d:R)+1)*B := by
  have g := boxTotal (tail d) u h
  rw [tail,List.length_range'] at g
  have c := cen (R:=R) d
  have z := Universal.interval (show -1 ≤ center R d by grind) c.2.1 g.1 g.2
  rw [law,tail]
  split
  · grind
  · have := h i (other.mpr ⟨by omega,belongs.mp hi⟩); grind

structure Near (d : Nat) (p : Nat → R) (A : R) : Prop where
  norm : normalized (fun i _ => p i) (states d)
  pos : ∀ i ∈ states d, 0 < p i
  close : ∀ i ∈ states d, -A < p i-center R d ∧ p i-center R d < A

def Response (d : Nat) (δ : R) (p : Nat → R) (f : R → R) :=
  ∀ x, total (states d) (fun i => p i*vec d (δ*x) i) = 1+x*f (1-x)

theorem realize (s : Safe (n+1) δ) (a : 0 < A) :
    ∃ w : R, 0 < w ∧ 4*((n:R)+1)*w < 1 ∧ ∀ f, Bound n w f →
      ∃ p, Near (n+1) p A ∧ Response (n+1) δ p f := by
  let d := n+1
  obtain ⟨B,b,u,v⟩ := tiny2 ((d:R)+1) ((d:R)+1) a (cen (R:=R) d).1
  obtain ⟨k,kp,g⟩ := code b s.pos n
  obtain ⟨w,h,j,r⟩ := tiny2 (1:R) (4*((n:R)+1)) kp (zero_lt_one (R:=R))
  refine ⟨w,h,by grind,?_⟩
  intro f hf
  obtain ⟨y,hb,e⟩ := g f (mono hf (by grind))
  refine ⟨law d y,⟨Fixed.norm _ _,?_,?_⟩,?_⟩
  · intro i hi; have := lawClose hb b i hi; unfold d at *; grind
  · intro i hi; have := lawClose hb b i hi; unfold d at *; grind
  · intro x; unfold d; rw [weight,e]

#print axioms realize
end Fixed
