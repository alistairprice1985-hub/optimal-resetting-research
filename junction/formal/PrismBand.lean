import PrismTwice
import PrismCollar
import BackdropTriple
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

open Backdrop
open Witness (Size)
variable {F₀ G₀ : Triple R}

def Band (Z : R) (n : Nat) (f : Map R) :=
  ∀ z : C R,1≤65536*z.re → mag (z*z)≤9*Z^2 →
    ∀ A : R,2^80≤A → 1+2*mag (z*z)≤A^2 → mag (f (z*z))≤A^n

theorem toGood (p : Twice Slit f₀) :
    ∃ F : Triple R,F.val=f₀ ∧ ∀ z,Slit z → Good F z := by
  obtain ⟨d,e,t⟩ := p
  exact ⟨⟨_,d,e⟩,rfl,fun z h => ⟨(t z h 0).1.diff,(t z h 0).2.diff,
    fun n => ⟨(t z h n).1.primal,(t z h n).2.primal,(t z h n).2.regular⟩⟩⟩

theorem Band.derivatives (u : Band Z n F₀.val) (h : ∀ z,Slit z → Good F₀ z)
    (hc : CompleteUnit R) (hz : 1≤Z) (p : 0<a) (b : 1024000*a^2=1)
    (x : a≤4*z₀.re) (y : mag z₀≤2*Z) (e : A=2^80*(1+mag z₀)) :
    Size A n 1 (F₀.val (z₀*z₀)) ∧ Size A (n+1) 1 (F₀.d (z₀*z₀)) ∧
      Size A (n+2) 1 (F₀.dd (z₀*z₀)) := by
  let d := (65536:R)⁻¹
  have i : 65536*d=1 := Field.mul_inv_cancel (by grind)
  have k : 2^80≤A := by
    rw [e]
    have := mul_nonneg (show (0:R)≤2^80 by grind) (magNN z₀)
    grind
  have l : mag (real (0:R))≤d := by rw [magReal (le_refl _)]; grind
  have j (v : C R) (q : mag v≤2*d) : mag (F₀.val ((z₀+v)*(z₀+v)))≤A^n := by
    obtain ⟨f,g,t⟩ := collarBounds i p b x y hz q
    rw [←e] at t
    exact u _ (by grind) g _ k t
  have g (v : C R) (q : mag v≤d) : mag (F₀.d ((z₀+v)*(z₀+v)))≤A^(n+1) := by
    have c := (collarBounds i p b x y hz (show mag v≤2*d by grind)).1
    apply collar hc i c (fun z sz => (h z sz).one) k
    intro w r
    rw [show z₀+v+w=z₀+(v+w) by apply Bridge.ext <;> simp <;> grind]
    exact j _ (by have := magAdd v w; grind)
  have t := j (real 0) (by grind)
  have w := g _ l
  have c := (collarBounds i p b x y hz (show mag (real (0:R))≤2*d by grind)).1
  rw [show z₀+real 0=z₀ by apply Bridge.ext <;> simp <;> grind] at t w c
  simp only [Size,Semiring.mul_one]
  exact ⟨t,w,collar hc i c (fun z sz => (h z sz).two) k g⟩

#print axioms Band.derivatives

end Prism
