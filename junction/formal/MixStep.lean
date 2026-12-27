import MixBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Mix
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a q u v w : Nat → R} {Q m x y z r : R}
variable {h t C : R}

def Quad (x y z h C : R) : Prop :=
  0 ≤ y-x+h*z ∧ y-x+h*z ≤ h^2*C*x

theorem combine (pu : ∀ i, 0 ≤ u i) (pv : ∀ i, 0 ≤ v i) (pw : ∀ i, 0 ≤ w i)
    (su : High.Sum u x) (sv : High.Sum v y) (sw : High.Sum w z)
    (k : ∀ i, Quad (u i) (v i) (t*w i) h C) : Quad x y (t*z) h C := by
  have l := High.transferSum (a:=-1) (b:=1) (c:=h*t) pu pv pw su sv sw (by
    intro i; have := (k i).1; grind)
  have r := High.transferSum (a:=1+h^2*C) (b:=-1) (c:=-h*t) pu pv pw su sv sw (by
    intro i; have := (k i).2; grind)
  unfold Quad
  grind

theorem step (x y : R) (hx : 0 < x) (hxx : x ≤ 1) (hy : 0 < y) (hyy : y ≤ 1)
    (rel : y-x = -h*z*x*y) (nz : 0 ≤ z) (bz : z ≤ Q) (m : R) (pm : 0 ≤ m) :
    Quad (m*x) (m*y) (1*((m*x)*(z*x))) h (Q^2) ∧
    Quad ((m*x)*(z*x)) ((m*y)*(z*y)) (2*((m*x)*(z*x)*(z*x))) h (3*Q^2) := by
  have X := le_of_lt hx
  have Y := le_of_lt hy
  have l : 0 ≤ z^2 := sq_nonneg
  have zQ : z^2 ≤ Q^2 := by have := product nz nz bz bz; grind
  have cn : 0 ≤ z^2*x*y := mul_nonneg (mul_nonneg l X) Y
  have cb : z^2*x*y ≤ Q^2 := by
    have := product l (mul_nonneg X Y) zQ (product X Y hxx hyy)
    grind
  have dn : 0 ≤ z^2*(y^2+2*x*y) := mul_nonneg l (by
    have := sq_nonneg (a:=y); have := mul_nonneg X Y; grind)
  have db : z^2*(y^2+2*x*y) ≤ 3*Q^2 := by
    have := product l (show 0 ≤ y^2 by exact sq_nonneg) zQ
      (show y^2 ≤ 1 by have := product Y Y hyy hyy; grind)
    grind
  have id1 : y-x+h*z*x*x=h^2*z^2*x*x*y := by
    have e := congrArg (fun t => h*z*x*t) rel
    dsimp only at e
    grind
  have id2 : y^2-x^2+2*h*z*x^3=h^2*z^2*x^2*(y^2+2*x*y) := by
    have e := congrArg (fun t => t^2) rel
    have f := congrArg (fun t => 2*x*t) id1
    dsimp only at e f
    grind
  constructor
  · have e := congrArg (fun t => m*t) id1
    dsimp only at e
    have hn := mul_nonneg (sq_nonneg (a:=h)) (mul_nonneg pm X)
    have := mul_nonneg hn cn
    have := mul_le_mul_of_nonneg_left cb hn
    unfold Quad; grind
  · have e := congrArg (fun t => m*z*t) id2
    dsimp only at e
    have hn := mul_nonneg (sq_nonneg (a:=h)) (mul_nonneg (mul_nonneg pm X) (mul_nonneg nz X))
    have := mul_nonneg hn dn
    have := mul_le_mul_of_nonneg_left db hn
    unfold Quad; grind

theorem Data.step (d : Data a q Q m) (hr : 0 ≤ r) (hh : 0 ≤ r+h) (i : Nat) :
    Quad (f a q r i) (f a q (r+h) i) (1*g a q r i) h (Q^2) ∧
    Quad (g a q r i) (g a q (r+h) i) (2*j a q r i) h (3*Q^2) := by
  obtain ⟨nz,bz⟩ := d.freq i
  obtain ⟨hx,xx,ex⟩ := recip hr nz
  obtain ⟨hy,yy,ey⟩ := recip hh nz
  apply Mix.step _ _ hx xx hy yy _ nz bz _ (d.mass i)
  have e := congrArg (fun t => S (r+h) (q i)*t) ex
  have p := congrArg (fun t => S r (q i)*t) ey
  dsimp only at e p
  grind

#print axioms Data.step
end Short.Mix
