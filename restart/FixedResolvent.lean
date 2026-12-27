import FixedMatrix
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
open FirstStep Transient Degree
variable {δ A r t : R}

theorem action (d : Nat) (δ : R) (v : Nat → R) {i : Nat} (hi : i ≤ d) :
    act (states d) (fun i j => H d δ i j t) v i =
      2*v i-center R d*total (states d) v-δ*act (states d) (J R d) v i := by
  have e : (fun j => v j * H d δ i j t) = fun j =>
      2*(v j*pick R i j)-center R d*v j-δ*(v j*J R d i j) := by funext; unfold H; grind
  rw [act,e,minus,minus,scale,scale,scale,extractOne hi]; rfl

theorem killing (u : Safe d δ) {i : Nat} (hi : i ∈ states d) :
    0 < act (states d) (fun i j => H d δ i j t) (fun _ => 1) i := by
  rw [action _ _ _ (belongs.mp hi),constTotal,size,Semiring.natCast_succ]
  have j := boxTotal (states d) (fun k => 1*J R d i k) (B:=(d:R)+1) (by
    intro k _; have := jBound (R:=R) d i k; grind)
  rw [size,Semiring.natCast_succ] at j
  have := mul_le_mul_of_nonneg_left j.2 (le_of_lt u.pos)
  have := mul_lt_mul_of_pos_right u.tiny (show 0 < (d:R)+1 by have := natpos (R:=R) d; grind)
  have := (cen (R:=R) d).2.2
  unfold act
  grind

theorem physical (u : Safe d δ) (p : Nat → R) (pos : ∀ i ∈ states d, 0 < p i) :
    FiniteChain.Physical (H d δ) (states d) (fun i _ => p i) t :=
  ⟨⟨fun _ _ _ _ h => le_of_lt (strict u _ h),_,fun i hi => ⟨zero_lt_one,killing u hi⟩⟩,
    fun i hi => le_of_lt (killing u hi),fun i hi => le_of_lt (pos i hi)⟩

def vec (d : Nat) (x : R) (i : Nat) :=
  if i=0 then 1-total (tail d) (fun k => x^k) else 1+x^i

theorem mass (d : Nat) (x : R) : total (states d) (vec d x) = (d:R)+1 := by
  rw [split,total]
  have s : total (tail d) (vec d x) = total (tail d) (fun k => 1+x^k) := by
    apply congrTotal
    intro i hi
    rw [vec,if_neg (by have := other.mp hi; omega)]
  rw [s,plus _ (fun _ => 1),constTotal,tail,List.length_range',vec,if_pos rfl]
  unfold tail; grind

theorem rowVec {i : Nat} (hi : i ∈ tail d) (x : R) :
    total (states d) (fun j => vec d x j * row R d i j) = x^(i-1) := by
  have g := other.mp hi
  have c := (cen (R:=R) d).2.2
  by_cases h : i=1
  · have e : (fun j => vec d x j * row R d i j) = fun j => center R d*vec d x j := by
      funext; rw [row,if_pos h]; grind
    rw [e,scale,mass,h]; grind
  have e : (fun j => vec d x j * row R d i j) =
      fun j => vec d x j*pick R (i-1) j-center R d*vec d x j := by
    funext; rw [row,if_neg h]; grind
  rw [e,minus,scale,mass,extractOne (show i-1 ≤ d by omega),vec,if_neg (by omega)]
  grind

theorem jvec {i : Nat} (hi : i ≤ d) (x : R) :
    x*act (states d) (J R d) (vec d x) i = vec d x i-1 := by
  have e (k : Nat) (hk : k ∈ tail d) :
      x*total (states d) (fun j => vec d x j * row R d k j) = x^k := by
    rw [rowVec hk]
    have g := Semiring.pow_succ x (k-1)
    rw [show k-1+1=k by have := other.mp hk; omega] at g
    grind
  by_cases z : i=0
  · subst i
    have s : act (states d) (J R d) (vec d x) 0 =
        (-1)*total (tail d) (fun k => total (states d) (fun j => vec d x j*row R d k j)) := by
      rw [exchange,←scale,act]
      apply congrTotal
      intro j hj
      dsimp only
      rw [J,if_pos rfl,scale]; grind
    have g := congrTotal _ _ _ e
    rw [scale] at g
    rw [s,vec,if_pos rfl]; grind
  · have g := e i (other.mpr ⟨by omega,hi⟩)
    simp only [act,J,if_neg z]
    rw [g,vec,if_neg z]
    grind

theorem vecSolve (hr : (2+r)*x=1) (δ : R) {i : Nat} (hi : i ∈ states d) :
    total (states d) (fun j => vec d (δ*x) j * L (H d δ) i j t r) = 1+r := by
  let v := vec d (δ*x)
  have e : (fun j => v j * L (H d δ) i j t r) =
      fun j => v j * H d δ i j t+r*(v j*pick R i j) := by
    funext; unfold L pick; grind
  have k := belongs.mp hi
  change total _ (fun j => v j * _) = _
  rw [e,FirstStep.plus,scale,extractOne k]
  change act (states d) (fun i j => H d δ i j t) v i+r*v i = _
  rw [action _ _ _ k]
  have c : center R d * total (states d) v = 1 := by
    unfold v; rw [mass]; have := (cen (R:=R) d).2.2; grind
  rw [c]
  have j : δ*x*act (states d) (J R d) v i = v i-1 := jvec k _
  have := congrArg ((2+r)*·) j
  have := congrArg (·*(δ*act (states d) (J R d) v i)) hr
  grind

#print axioms vecSolve
end Fixed
