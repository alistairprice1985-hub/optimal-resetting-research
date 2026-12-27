import FixedTaperField

/-! The physical path may be read in either order. "Active" means the
arm on which the optical correction is installed, independently of its
position relative to the starting point. -/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 350000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

def active (rev : Bool) (b c a : R) (C S Y : R → R → R) (r : R) :=
  a*first rev (S r 1) (vertical b c C Y r)
def passive (rev : Bool) (b c g : R) (C S Y : R → R → R) (r : R) :=
  g*last rev (S r 1) (vertical b c C Y r)

def Chart (rev : Bool) (b c a g d t : R) (S : R → Prop)
    (C S₀ Y : R → R → R) (P s V A : R → R) :=
  ∀ y, S y →
    let r := rate t d y
    let x := axis d y
    let j := active rev b c a C S₀ Y r
    let k := passive rev b c g C S₀ Y r
    let z := joint b c S₀ Y r
    k≤4*j ∧ ∃ m, x*m=x+a-1 ∧
      a*g*(C r 1-1)=m*(r*P y) ∧
      base x j z=m*base x (reset r (s y)) (reset r (A y)) ∧
      k-g=m*(r*V y)

theorem normalizeLeg (i : 0<a) (e : x=a*y) : x*a⁻¹=y := by
  rw [e,show a*y*a⁻¹=(a*a⁻¹)*y by grind (ematch := 0),Field.mul_inv_cancel (by grind (ematch := 0)),Semiring.one_mul]

theorem bounds (k : 100000000*h≤1) (l : x≤h*2) (p : y≤h*6) :
    1+x≤2 ∧ 1+y≤2 := by grind (ematch := 0)

theorem raw (hc : CompleteUnit R) (w : Window S δ n D d t h)
    (p : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (i : 0<b) (u : ∀ x,Inside 1 x → J₀.w x=1) :
    ∃ P s v z α,FieldData S δ n P s v z b α h ∧
    ∀ y,S y →
      let r:=rate t d y
      C₀ r 1=1+r*P y ∧ S₀ r 1=reset r (s y) ∧
      vertical b c C₀ Y₀ r=reset r (v y) ∧ joint b c S₀ Y₀ r=reset r (z y) ∧
      S₀ r 1≤2 ∧ vertical b c C₀ Y₀ r≤2 := by
  obtain ⟨P,s,v,z,α,m,l⟩:=field hc w.rateBound (fun _ j => w.nn j) (by have :=w.cap;grind (ematch := 0))
    p i u
  refine ⟨P,s,v,z,α,m,?_⟩
  intro y j
  have k:=p.last
  obtain ⟨g,l,r,t₀⟩:=l _ j
  have w₁ := normalizeLeg k r
  have w₂ := normalizeLeg (mul_pos i k) t₀
  refine ⟨g,l,w₁,w₂,?_⟩
  change S₀ (rate t d y) 1≤2 ∧ vertical b c C₀ Y₀ (rate t d y)≤2
  rw [l,vertical,w₁]
  exact bounds w.cap ((w.rateBound.mul m.middle).bound j).2 ((w.rateBound.mul m.suffix).bound j).2

theorem ordered (rev : Bool) (i : 1≤x) (j : 1≤y) (k : 1≤a)
    (l : 0≤g) : 1≤a*first rev x y ∧ 0≤g*last rev x y ∧
    g≤g*last rev x y ∧ a≤a*first rev x y := by
  have w : 1≤first rev x y ∧ 1≤last rev x y := by
    cases rev
    · exact ⟨i,j⟩
    exact ⟨j,i⟩
  have := mul_le_mul_of_nonneg_left w.1 (show 0≤a by grind (ematch := 0))
  have := mul_le_mul_of_nonneg_left w.2 l
  grind (ematch := 0)

theorem balanced (rev : Bool) (i : 1≤x) (j : 1≤y) (p : x≤2) (q : y≤2)
    (k : 1≤a) (l : 0≤g) (u : g≤1) :
    g*last rev x y≤4*(a*first rev x y) := by
  have h := (ordered rev i j k l).1
  have w : last rev x y≤2 := by cases rev;exact q;exact p
  have := mul_le_mul_of_nonneg_left w l
  grind (ematch := 0)

end Optical.Taper.Fixed
