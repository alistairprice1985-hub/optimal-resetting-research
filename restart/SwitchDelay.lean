import SwitchHub
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}


def lost (τ H r : R) := H*r/(r+τ)
def pad (τ H r : R) := 2*H*τ/(r+τ)
def travel (j : Site R) (r : R) :=
  out j*(r+j.a+half j.a)/((r+j.a)*(r+j.a))
def time (xs : List (Site R)) (τ H r : R) :=
  1+pad τ H r+total xs (fun j => travel j r)

theorem travelEq (v : Valid j) (l : 0≤r) :
    travel j r*((r+j.a)*(r+j.a))=out j*(r+j.a+half j.a) :=
  denom (denPos v l)

theorem travelCap (v : Valid j) (l : 0≤r) : 0≤travel j r ∧ travel j r≤24*j.mass := by
  have a := mul_pos v.mp v.ap
  have ar := mul_nonneg (le_of_lt a) l
  have aa := mul_pos a v.ap
  have rr := mul_nonneg (le_of_lt v.mp) (mul_nonneg l l)
  have h := congrArg (·*(j.mass*j.a)) (halfEq j.a)
  have t := travelEq v l
  unfold out at t
  constructor <;> apply (mul_le_mul_iff_of_pos_right (denPos v l)).mp <;> grind

theorem totalCap (v : ValidList xs) (l : 0≤r) :
    0≤total xs (fun j => travel j r) ∧ total xs (fun j => travel j r)≤24*mass xs := by
  induction xs with
  | nil => simp only [mass,total]; grind
  | cons j xs ih =>
    have := ih (fun _ m => v _ (by simp [m]))
    have := travelCap (v j (by simp)) l
    change 0≤travel j r+_ ∧ travel j r+total xs _≤24*(j.mass+mass xs)
    grind

theorem lostBounds (tp : 0<τ) (h : 0≤H) (l : 0≤r) :
    0≤lost τ H r ∧ lost τ H r≤H := by
  have p : 0<r+τ := by grind
  have e : lost τ H r*(r+τ)=H*r := denom p
  have := mul_nonneg h l; have := mul_nonneg h (le_of_lt tp)
  constructor <;> apply (mul_le_mul_iff_of_pos_right p).mp <;> grind

theorem timeBounds (tp : 0<τ) (h : 0≤H) (v : ValidList xs) (sm : 1000*(mass xs+H)≤1)
    (l : 0≤r) : 1≤time xs τ H r ∧ 16*time xs τ H r≤17 := by
  have p : 0<r+τ := by grind
  have e : pad τ H r*(r+τ)=2*H*τ := denom p
  have := mul_nonneg h l; have := mul_nonneg h (le_of_lt tp)
  have b : 0≤pad τ H r ∧ pad τ H r≤2*H := by
    constructor <;> apply (mul_le_mul_iff_of_pos_right p).mp <;> grind
  have := totalCap v l; unfold time; grind

theorem cancelR (p : 0<a) (e : x*a=y*a) : x=y := by
  have : x≤y := (mul_le_mul_iff_of_pos_right p).mp (by rw [e]; exact le_refl _)
  have : y≤x := (mul_le_mul_iff_of_pos_right p).mp (by rw [e]; exact le_refl _)
  grind

theorem oneBranch (v : Valid j) (l : 0≤r)
    (f : j.a*x-half j.a*y-(half j.a-(8-θ X j)*u)*m+r*x = 1+r*m)
    (g : j.a*y-(j.a-(8+θ X j)*u)*m+r*y = 1+r*m) :
    out j*(m-x)=(8*u*m-1)*travel j r+8*u*m*(θ X j*bump j r-θ X j*j.mass) := by
  have ex : (r+j.a)*(x-m)=1-(8-θ X j)*u*m+half j.a*(y-m) := by
    have := congrArg (·*m) (halfEq j.a)
    grind
  have ey : (r+j.a)*(y-m)=1-(8+θ X j)*u*m := by grind
  have e : (r+j.a)*(r+j.a)*(m-x) =
      (r+j.a)*((8-θ X j)*u*m-1)+half j.a*((8+θ X j)*u*m-1) := by
    have := congrArg (·*(r+j.a)) ex
    have := congrArg (·*half j.a) ey
    grind
  have q : out j*(half j.a-(r+j.a))=8*(j.mass*r*r-j.mass*((r+j.a)*(r+j.a))) := by
    have := congrArg (·*(j.mass*j.a)) (halfEq j.a)
    unfold out; grind
  apply cancelR (denPos v l)
  have := congrArg (·*out j) e
  have := congrArg (·*(8*u*m-1)) (travelEq v l)
  have := congrArg (·*(8*u*m*θ X j)) (bumpId v l)
  have := congrArg (·*(θ X j*u*m)) q
  grind

theorem oneBase (tp : 0<τ) (l : 0≤r)
    (f : τ*x-(τ-4*u)*m+r*x=1+r*m) :
    2*H*τ*(m-x)=(8*u*m-1)*pad τ H r+8*u*m*(lost τ H r-H) := by
  have p : 0<r+τ := by grind
  have e : pad τ H r*(r+τ)=2*H*τ := denom p
  have b : lost τ H r*(r+τ)=H*r := denom p
  apply cancelR p
  have := congrArg (·*(8*u*m-1)) e
  have := congrArg (·*(8*u*m)) b
  have := congrArg (·*(2*H*τ)) f
  grind

#print axioms oneBranch
end Switch.Design
