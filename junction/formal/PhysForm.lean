import PhysBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s t a b m L K : R} {f g u v w : R → R}

abbrev Test (R : Type) [Field R] [LE R] [LT R] := {f : R → R // Regular f}
def one : Test R := ⟨_,regularC 1⟩

noncomputable def mult (w : R → R) (f g : Test R) := fun x => w x*f.val x*g.val x
noncomputable def J (w : R → R) (f g : Test R) := I (mult w f g)
noncomputable def dot (w : R → R) (a b : R) (f g : Test R) := J w f g b-J w f g a

variable {x y : Test R}

theorem jm (rw : Regular w) (x y : Test R) : Regular (mult w x y) :=
  prod (prod rw x.property) y.property

theorem jzero (hc : CompleteUnit R) (rw : Regular w) (x y : Test R) :
    J w x y 0=0 := (ftc hc (jm rw x y)).1

theorem jd (hc : CompleteUnit R) (rw : Regular w) (x y : Test R) :
    D (J w x y) (mult w x y) := (ftc hc (jm rw x y)).2

theorem jsym (w : R → R) (x y : Test R) : J w x y=J w y x := by
  have e : mult w x y=mult w y x := by
    funext t
    unfold mult
    grind
  unfold J
  rw [e]

theorem inner (hc : CompleteUnit R) (rw : Regular w) (ha : 0 ≤ a) (ab : a ≤ b)
    (nn : ∀ t, a ≤ t → t ≤ b → 0 ≤ w t) : Form (dot w a b) := by
  constructor
  · intro x y
    unfold dot
    rw [jsym w x y]
  · intro x
    have h := rise hc (jd hc rw x x) ha ab (by
      intro t l h
      have := mul_nonneg (nn t l h) (sq_nonneg (a:=x.val t))
      unfold mult
      grind)
    unfold dot
    grind
  · intro x y c d
    have k := ((scaled (c^2) (jd hc rw x x)).add (scaled (2*c*d) (jd hc rw x y))).add
      (scaled (d^2) (jd hc rw y y))
    have z := rise hc k ha ab (by
      intro t l h
      have := mul_nonneg (nn t l h) (sq_nonneg (a:=c*x.val t+d*y.val t))
      unfold scale mult
      grind)
    unfold scale at z
    unfold dot
    grind

theorem whole (hc : CompleteUnit R) (rw : Regular w) (l : 0 ≤ L)
    (nn : Nonneg L w) : Form (fun x y => J w x y L) := by
  have p : (fun x y => J w x y L)=dot w 0 L := by
    funext x y
    unfold dot
    rw [jzero hc rw]; grind
  rw [p]
  exact inner hc rw (le_refl _) l (fun t a b => nn _ ⟨a,b⟩)

theorem oneDot (f : Test R) :
    J w f one=I (wt w f.val) := by
  have e : mult w f one=wt w f.val := by
    funext t
    change w t*f.val t*1=w t*f.val t
    grind
  unfold J
  rw [e]

theorem massIdentity (w : R → R) : J w one one=I w := by
  have e : mult w one one=w := by
    funext t
    change w t*1*1=w t
    grind
  unfold J
  rw [e]

#print axioms inner
#print axioms whole
end Short.Phys
