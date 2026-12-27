import RegProduct
import RegPath
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K A B : R} {f g u v w F G h : R → R}

theorem regularC (x : R) : Reg L (fun _ => x) := ofBV (fixed x L)

theorem rise (hc : CompleteUnit R) (p : Pr L F f)
    (ha : 0 ≤ a) (ab : a ≤ b) (bl : b ≤ L) (l : ∀ t, a ≤ t → t ≤ b → 0 ≤ f t) :
    F a ≤ F b := by
  obtain ⟨K,_,z⟩ := p.ok.bound
  have := p.increment hc ha ab bl
    (fun t i j => ⟨l t i j,(z t ⟨le_trans ha i,le_trans j bl⟩).2⟩)
  grind

abbrev Test (L : R) := {f : R → R // Reg L f}
def one : Test L := ⟨_,regularC 1⟩

noncomputable def mult (w : R → R) (f g : Test L) := fun x => w x*f.val x*g.val x
noncomputable def J (w : R → R) (f g : Test L) := I (mult w f g)
noncomputable def dot (w : R → R) (a b : R) (f g : Test L) := J w f g b-J w f g a

variable {x y : Test L}

theorem jm (rw : Reg L w) (x y : Test L) : Reg L (mult w x y) :=
  (rw.mul x.property).mul y.property


theorem jzero (hc : CompleteUnit R) (rw : Reg L w) (hl : 0 ≤ L) (x y : Test L) :
    J w x y 0=0 := (jm rw x y).zero hc hl

theorem jd (hc : CompleteUnit R) (rw : Reg L w) (x y : Test L) :
    Pr L (J w x y) (mult w x y) := Pr.primitive (jm rw x y) hc

theorem jsym (w : R → R) (x y : Test L) : J w x y=J w y x := by
  have e : mult w x y=mult w y x := by
    funext t
    unfold mult
    grind
  unfold J
  rw [e]

theorem inner (hc : CompleteUnit R) (rw : Reg L w) (ha : 0 ≤ a) (ab : a ≤ b) (bl : b ≤ L)
    (nn : ∀ t, a ≤ t → t ≤ b → 0 ≤ w t) : Form (dot (L:=L) w a b) := by
  constructor
  · intro x y
    unfold dot
    rw [jsym w x y]
  · intro x
    have h := rise hc (jd hc rw x x) ha ab bl (by
      intro t l h
      have := mul_nonneg (nn t l h) (sq_nonneg (a:=x.val t))
      unfold mult
      grind)
    unfold dot
    grind
  · intro x y c d
    have k := (((jd hc rw x x).scale hc (c^2)).plus ((jd hc rw x y).scale hc (2*c*d)) hc).plus
      ((jd hc rw y y).scale hc (d^2)) hc
    have z := rise hc k ha ab bl (by
      intro t l h
      have := mul_nonneg (nn t l h) (sq_nonneg (a:=c*x.val t+d*y.val t))
      unfold mult
      grind)
    unfold dot
    grind

theorem whole (hc : CompleteUnit R) (rw : Reg L w) (l : 0 ≤ L)
    (nn : Nonneg L w) : Form (fun (x y : Test L) => J w x y L) := by
  have p : (fun (x y : Test L) => J w x y L)=dot w 0 L := by
    funext x y
    unfold dot
    rw [jzero hc rw l]; grind
  rw [p]
  exact inner hc rw (le_refl _) l (le_refl _) (fun t a b => nn _ ⟨a,b⟩)

theorem oneDot (f : Test L) :
    J w f one=I (wt w f.val) := by
  have e : mult w f one=wt w f.val := by
    funext t
    change w t*f.val t*1=w t*f.val t
    grind
  unfold J
  rw [e]

theorem massIdentity (L : R) (w : R → R) : J w (one (L:=L)) one=I w := by
  have e : mult w (one (L:=L)) one=w := by
    funext t
    change w t*1*1=w t
    grind
  unfold J
  rw [e]

#print axioms inner
#print axioms whole

end Short.RI
