import ContrastPacket
import CorrectCompact
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}
open Correct
variable {X₀ Y₀:Nat → R → R} {U₀:Nat → Nat → R → R}

theorem closeD (p:D f g) (l:0≤x) (h:0<δ) :
    ∃ d,0<d ∧ ∀ y,0≤y → x-d<y → y<x+d → f x-δ<f y ∧ f y<f x+δ := by
  obtain ⟨s,i,w,z,j⟩ := p.jet x l
  have b := (Bdd.const (g x)).add (Bdd.rate.mul z)
  obtain ⟨t,m,q⟩ := keepsign h (t:=(0:R)) (le_refl _) zero_le_one b
  obtain ⟨v,u,j₀⟩ := keepsign h (t:=(0:R)) (le_refl _) zero_le_one b.neg
  obtain ⟨a,e,y,r⟩ := smaller m u
  obtain ⟨d,p₀,q₀,s₀⟩ := smaller e i
  refine ⟨d,p₀,?_⟩
  intro y l u o
  have w₀ := j (y-x) (by grind) (by grind) (by grind)
  rw [show x+(y-x)=y by grind] at w₀
  have := q (y-x) (by grind) (by grind)
  have := j₀ (y-x) (by grind) (by grind)
  grind

theorem Pure.increasing (p:Pure X₀) (hc:CompleteUnit R) (i:Nat) (x₀:0≤x) (t:x≤y) :
    X₀ i x≤X₀ i y :=
  Reflect.weak hc (p.1 i) x₀ t (fun z h _=>p.nn _ _ (by grind))

theorem Pure.sec (p:Pure X₀) (hc:CompleteUnit R) (i:Nat) (x₀:0≤x) (t:x≤y) :
    (y-x)*X₀ (i+1) x≤X₀ i y-X₀ i x ∧ X₀ i y-X₀ i x≤(y-x)*X₀ (i+1) y := by
  have a := Reflect.weak hc ((p.1 i).sub (D.id.mul (D.const (X₀ (i+1) x)))) x₀ t
    (by intro z u v;have := p.increasing hc (i+1) x₀ (le_of_lt u);grind)
  have b := Reflect.weak hc ((D.id.mul (D.const (X₀ (i+1) y))).sub (p.1 i)) x₀ t
    (by intro z u v;have := p.increasing hc (i+1) (x:=z) (by grind) (le_of_lt v);grind)
  grind

theorem fixedTrend (hc:CompleteUnit R) (p:Pure X₀) (u:∀ n,Pure (U₀ n))
    (v:∀ x,0<x → Lim (fun i=>U₀ i 0 x) (X₀ 0 x)) (j:Nat) (a:0<x) :
    Lim (fun i=>U₀ i j x) (X₀ j x) := by
  induction j generalizing x with
  | zero => exact v x a
  | succ j ih =>
    intro δ l
    obtain ⟨d,e,close⟩ := closeD (p.1 (j+1)) (le_of_lt a) l
    obtain ⟨h,ph,l₁,l₂⟩ := smaller a e
    have lo : h*(X₀ (j+1) x-δ)<X₀ j x-X₀ j (x-h) := by
      have s := (close (x-h) (by grind) (by grind) (by grind)).1
      have c := (p.sec hc j (x:=x-h) (by grind) (y:=x) (by grind)).1
      have := mul_lt_mul_of_pos_left s ph;grind
    have hi : X₀ j (x+h)-X₀ j x<h*(X₀ (j+1) x+δ) := by
      have s := (close (x+h) (by grind) (by grind) (by grind)).2
      have c := (p.sec hc j (le_of_lt a) (y:=x+h) (by grind)).2
      have := mul_lt_mul_of_pos_left s ph;grind
    apply (((ih a).sub (ih (x:=x-h) (by grind))).low lo).and
      (((ih (x:=x+h) (by grind)).sub (ih a)).up hi) |>.imp
    intro i h₀
    have b := ((u i).sec hc j (x:=x-h) (by grind) (y:=x) (by grind)).2
    have c := ((u i).sec hc j (le_of_lt a) (y:=x+h) (by grind)).1
    unfold DiskProof.Close
    constructor <;> apply (mul_lt_mul_iff_of_pos_left ph).mp <;> grind
end Contrast
