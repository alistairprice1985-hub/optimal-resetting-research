import ArmAbsData
import VariationMultiplicity
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
variable {X₀ Y₀ : Nat → R → R}
open Variation

theorem signNZ (i:Nat) : (Tower.signFac i:R)≠0 := by
  have := Tower.pos (R:=R) i
  rcases Tower.signs (R:=R) i with h|h <;> grind

theorem normalize (s₀ : Smooth X₀ Y₀) :
    ∃ V : Nat → R → R, (∀ i x,Tower.signFac i*V i x=Y₀ i x) ∧ ∀ n,Ladder V n := by
  let V := fun i x => (Tower.signFac i)⁻¹*Y₀ i x
  have e (i:Nat) (x:R) : Tower.signFac i*V i x=Y₀ i x := by
    unfold V
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (signNZ _),Semiring.one_mul]
  refine ⟨V,e,?_⟩
  intro n i j
  apply ((Der.const (Tower.signFac i)⁻¹).mul (Prism.der (s₀.den i))).eq
  intro x
  have h := e (i+1) x
  rw [Tower.signFac] at h
  have := Field.inv_mul_cancel (signNZ (R:=R) i)
  rw [←h]
  grind

theorem leibniz (o : Model X₀ Y₀ m) (hx : 0<x)
    (v : ∀ j,1≤j → j≤i → m j x=0) : X₀ i x=m 0 x*Y₀ i x := by
  obtain ⟨V,e,d⟩ := normalize o.smooth
  have a : Tower.Valid X₀ i := fun j _ => Prism.der (o.smooth.num j)
  have b : Ladder (convolution m V) i := fun j h => convolution_der (o.ladder i) (d i) h
  have c : ∀ x,0<x → X₀ 0 x=Tower.ordinary (convolution m V) 0 x := by
    intro x h
    rw [o.base x h,←e 0 x]
    simp only [Tower.ordinary,convolution,partialSum,Nat.sub_zero]
    grind
  have w (n:Nat) (hn:n≤i) :
      partialSum (fun j => m j x*V (i-j) x) (n+1)=m 0 x*V i x := by
    induction n with
    | zero => simp only [partialSum,Nat.sub_zero];grind
    | succ n ih => rw [partialSum,ih (by omega),v _ (by omega) hn];grind
  rw [Tower.unique a (Tower.valid b) c i (le_refl _) _ hx,Tower.ordinary,convolution,w i (le_refl _),←e i x]
  grind

theorem converted (o : Model X₀ Y₀ m) (r : Roots (Stationary m) n t F) :
    Roots (osc X₀ Y₀) n t F := by
  refine ⟨r.range,r.mono,?_⟩
  intro i j l a e
  have p := (r.range i (by omega)).1
  have h (k : Nat) (u : 1≤k) (v : k≤j-i+1) : m k (F i)=0 := by
    have b := r.mono i (i+k-1) (by omega) (by omega)
    have c := r.mono (i+k-1) j (by omega) a
    have w := r.vanish i (i+k-1) (by omega) (by omega) (by grind)
    rw [Stationary,show i+k-1-i+1=k by omega] at w
    exact w
  exact Model.vanishes (t:=m 0 (F i)) o.smooth p
    (leibniz o p (fun k u v=>h k u (by omega))) (leibniz o p h)

theorem oscillations (hc : CompleteUnit R) (o : Model X₀ Y₀ m)
    (r : Roots (Stationary m) n t F) : Rolle (osc X₀ Y₀) n t := by
  intro j _ x y p l _ u v
  obtain ⟨z,h,k,b⟩ := (o.smooth.rate j).rolle hc (le_of_lt p) l (u.trans v.symm)
  have g := o.smooth.grow j (x:=z) (by grind)
  change gain Y₀ j z * osc X₀ Y₀ (j+1) z=0 at b
  have w := congrArg (fun a => (gain Y₀ j z)⁻¹*a) b
  have := Field.inv_mul_cancel (show gain Y₀ j z≠0 by grind)
  exact ⟨z,h,k,by grind⟩
#print axioms converted
end ArmAbs
