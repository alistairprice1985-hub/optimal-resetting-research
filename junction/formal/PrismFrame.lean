import PrismSeries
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

variable {T T₁ T₂ : R → High.Block R} {φ : R → R}
structure Frame (L : R) (ρ : R → R) (T : R → High.Block R) (φ : R → R) : Prop where
  length : 0≤L
  density : Density L ρ
  basis : ∀ t,0<t → Basis L t ρ (values (T t))
  cos : ∀ (hc : CompleteUnit R) (v : Density L ρ),
    Realizes (coeff (kernel hc v).op (mono 0) L) (fun t => (T t).C)
  sin : ∀ (hc : CompleteUnit R) (v : Density L ρ),
    Realizes (coeff (kernel hc v).op (mono 1) L) (fun t => (T t).S)
  back : JetCurve (fun t => (T t).D)
  flux : Moments.Der (fun t => (T t).E.v) (fun t => (T t).E.d)
  scale : ∀ t,0<t → t*(T t).S.d=φ t*(T t).S.v
  point : L=0 → ∀ t,0<t → φ t=0 ∧ T t=High.empty R
  smooth : ∃ dφ, Moments.Der φ dφ

theorem Frame.axis (p : Frame L ρ T φ) (hc : CompleteUnit R)
    (hs : 0<s) : Axis L ρ s (φ s) (T s) := by
  refine ⟨_,_,_,_,_,p.basis,(curve (p.cos hc p.density).curve).first,
    (curve (p.sin hc p.density).curve).first,p.flux,p.back.first,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,p.scale s hs⟩

theorem Frame.block (p : Frame L ρ T φ) (hc : CompleteUnit R)
    (hs : 0<s) : AxisOrPoint L ρ s (φ s) (T s) := by
  by_cases z : L=0
  · exact Or.inr ⟨z,p.point z s hs⟩
  exact Or.inl ⟨by have := p.length; grind,p.axis hc hs⟩

theorem Frame.valid (p : Frame L ρ T φ) (hc : CompleteUnit R)
    (hs : 0<s) : High.Valid s (φ s) (T s) :=
  ((p.block hc hs).segment hc p.density hs).valid hs

theorem Frame.nonneg (p : Frame L ρ T φ) (hc : CompleteUnit R)
    (hs : 0<s) : 0≤φ s := by
  rcases p.valid hc hs with a|⟨b,_⟩
  · exact a.nonneg
  rw [b]; exact le_refl _

theorem fluxDer {M₀ : R → Matrix R} (hc : CompleteUnit R) (l : 0<L)
    (v : Density L ρ) (p : ∀ t,0<t → Basis L t ρ (M₀ t))
    (q : JetCurve U) (z : JetCurve V) (w : JetCurve P)
    (j : ∀ t,0<t → (U t).v=(M₀ t).C ∧ (V t).v=(M₀ t).S)
    (k : ∀ t,0<t → (P t).v=(M₀ t).D) :
    ∃ H φ f, Moments.Der (fun t => (M₀ t).E) H ∧ Moments.Der φ f ∧
      ∀ t,0<t → t*(V t).d=φ t*(V t).v := by
  have y : ∀ t,0<t → 0<(V t).v := fun t ht =>
    (j t ht).2.symm ▸ ((p t ht).positive hc v l ht).2
  have inv := Arbor.reciprocal z.first y
  refine ⟨_,_,_,derOf (((q.first.mul w.first).sub (Moments.Der.const 1)).mul inv) ?_ (fun _ _ => rfl),(Moments.Der.id.mul z.second).mul inv,?_⟩
  · intro x a
    rw [(j x a).1,(k x a),(j x a).2]
    rw [show (M₀ x).C*(M₀ x).D-1=(M₀ x).E*(M₀ x).S by have := (p x a).det hc; grind,
        Semiring.mul_assoc,Field.mul_inv_cancel (show (M₀ x).S≠0 by
          have := ((p x a).positive hc v l a).2; grind),Semiring.mul_one]
  intro t ht
  have := Field.mul_inv_cancel (show (V t).v≠0 by have := y t ht; grind)
  rw [Semiring.mul_assoc (t*(V t).d),CommSemiring.mul_comm _ (V t).v,this,Semiring.mul_one]

end Prism
