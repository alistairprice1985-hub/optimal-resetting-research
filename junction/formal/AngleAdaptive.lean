import AngleVariable
import AngleTree
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
open Short.Phys
namespace Short.Angle
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r a b c L K s e t x y m n q : R} {f g u v w h j : R → R}
variable {L₁ L₂ K₁ K₂ : R} {w₁ w₂ : R → R}
variable {d : Segment w₁ L₁ K₁} {e : Segment w₂ L₂ K₂}
variable {C S A B : R → R → R} {P T V W : R → Jet R}


theorem weightPos (hc : CompleteUnit R) (speed : Speed 1 w)
    (hb : 0 < b) (hl : 0 < c) (unit : b+c=1) : 0 < weight w b c := by
  have j := (fixed hc speed (le_of_lt hb) hl unit).cross
  have h : 0 < b^2+c^2 := by
    have := mul_pos hb hb
    have := mul_pos hl hl
    grind
  have := mul_pos (mul_pos h hb) hl
  grind

/-- The two tests use, respectively, only contrast and length or
the actual total mass and integrated squared tail of the arm. -/
def Accept (w : R → R) (b c : R) (d : Segment w₁ L₁ K₁) :=
  9*K₁*L₁^2*b*c ≤ 24*weight w b c ∨
  b*c*d.B one one ≤ weight w b c*d.mass

theorem armLow (p : Solver d) (hw : 0 < weight w b c)
    (hq : 0 ≤ q) (eq : weight w b c*q=b*c) (h : Accept w b c d) :
    0 ≤ (p.model.X 0).v+q*(p.model.X 0).d := by
  cases h with
  | inl cap =>
    apply geometry d.complete hq p.model p.geometry
    apply YLow.cancel hw
    rw [show weight w b c*(3*q*K₁*L₁^2)=3*K₁*L₁^2*(weight w b c*q) by grind,eq]
    grind
  | inr exactMass =>
    have loss : p.model.loss 0=d.B one one := by
      change d.B (p.f 0) (p.f 0)=_
      rw [p.f0]
    change 0 ≤ p.model.mass+q*(-p.model.loss 0)
    rw [p.atZero,loss]
    apply YLow.cancel hw
    rw [show weight w b c*(d.mass+q*(-d.B one one))=
      weight w b c*d.mass-(weight w b c*q)*d.B one one by grind,eq]
    grind

theorem adaptive (hc : CompleteUnit R) (speed : Speed 1 w)
    (d : Segment w₁ L₁ K₁) (e : Segment w₂ L₂ K₂)
    (bh : 0 < b) (hl : 0 < c) (unit : b+c=1) :
    ∃ M : R → Jet R, Curve M ∧
      (∀ r, 0 ≤ r → ∀ x, Mean w w₁ w₂ b c L₁ L₂ r x ↔ x=(M r).v) ∧
      ((Accept w b c d ∨ Accept w b c e) → Unimodal M) := by
  have hb := le_of_lt bh
  have hw := weightPos hc speed bh hl unit
  have bc := mul_pos bh hl
  let aa := 6*weight w b c*(b*c)⁻¹
  have ha : 0 < aa := mul_pos (mul_pos (by grind) hw) (inv_pos_iff.mpr bc)
  have aeq : aa*b*c=6*weight w b c := by
    unfold aa
    rw [Semiring.mul_assoc (6*weight w b c*(b*c)⁻¹),Semiring.mul_assoc,
      Field.inv_mul_cancel (by grind)]
    grind
  have l := variableCertificate hc speed bh hl unit (show aa*b*c ≤ 6*weight w b c by
    rw [aeq]; exact le_refl _)
  obtain ⟨C,S,A,B,P,T,V,W,a,i,z⟩ := physicalExists hc speed hb hl unit
  obtain ⟨p⟩ := solverExists d
  obtain ⟨q⟩ := solverExists e
  let M := profile P T V W p.model.X q.model.X
  have v := z.factors
  have cv : Curve M := z.mean.toCurve.mean v.s.toCurve v.v.toCurve v.w.toCurve
    p.model.smooth q.model.smooth
  have m (r : R) (hr : 0 ≤ r) : Mean w w₁ w₂ b c L₁ L₂ r (M r).v := by
    by_cases s : r=0
    · subst r
      change Mean _ _ _ _ _ _ _ _ (val (profile P T V W p.model.X q.model.X) 0)
      rw [originValue p q hc hb hl unit a i z]
      exact originMean hc speed d e hb hl unit
    exact positiveMean p q hc hb hl unit a i z (by grind)
  refine ⟨M,cv,?_,?_⟩
  · intro r hr x
    exact ⟨fun h => only hc speed d e hb hl unit hr h (m r hr),
      fun e => by rw [e]; exact m r hr⟩
  obtain ⟨u,hu,eq⟩ := normalize ha
  obtain ⟨st,sv,sw⟩ := slopes hc a i hb hl unit z ha eq l

  have eqw : weight w b c*u=b*c := by
    have x := congrArg (fun t => t*u) aeq
    dsimp only at x
    rw [show aa*b*c*u=aa*u*(b*c) by grind,eq] at x
    grind
  intro cut
  cases cut with
  | inl h =>
    exact criterion hc hu z.mean v.s v.v v.w v.vpos st sv sw p.model.response q.model.response
      (armLow p hw hu eqw h)
  | inr h =>
    have l : M=profile P V T W q.model.X p.model.X := funext (fun r => swap r _ _ _ _ _ _)
    rw [l]
    exact criterion hc hu z.mean v.v v.s v.w v.spos sv st sw q.model.response p.model.response
      (armLow q hw hu eqw h)

/-- Direct statement in terms of the spatial mean. No scattering data,
boundary solutions, mixtures, Taylor bounds or rate derivatives as inputs. -/
theorem variableCutoff (hc : CompleteUnit R) (speed : Speed 1 w)
    (w₁speed : Speed L₁ w₁) (w₂speed : Speed L₂ w₂)
    (l₁ : 0 < L₁) (l₂ : 0 < L₂)
    (k₁ : ∀ t, Inside L₁ t → w₁ t ≤ K₁)
    (k₂ : ∀ t, Inside L₂ t → w₂ t ≤ K₂)
    (hb : 0 < b) (hl : 0 < c) (unit : b+c=1)
    (cut : 9*K₁*L₁^2*b*c ≤ 24*weight w b c ∨ 9*K₂*L₂^2*b*c ≤ 24*weight w b c) :
    ∃ M : R → Jet R, Curve M ∧ Unimodal M ∧
      ∀ r, 0 ≤ r → ∀ x, Mean w w₁ w₂ b c L₁ L₂ r x ↔ x=(M r).v := by

  obtain ⟨M,cv,s,t⟩ := adaptive hc speed ⟨hc,l₁,w₁speed,k₁⟩ ⟨hc,l₂,w₂speed,k₂⟩ hb hl unit
  exact ⟨M,cv,t (cut.elim (fun h => .inl (.inl h)) (fun h => .inr (.inl h))),s⟩

#print axioms adaptive
#print axioms variableCutoff
end Short.Angle
