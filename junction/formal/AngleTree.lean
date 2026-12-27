import AngleKernel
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

/-- A model on the entire nonnegative rate axis, with the elapsed
mean characterized by its spatial Poisson equation including at zero.
The speed on the start-to-target path needs no upper contrast input. -/
theorem certified (hc : CompleteUnit R) (speed : Speed 1 w)
    (d : Segment w₁ L₁ K₁) (e : Segment w₂ L₂ K₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (ha : 0 < a) (l : Certificate w b c a) :
    ∃ M : R → Jet R, Curve M ∧
      (∀ r, 0 ≤ r → ∀ x, Mean w w₁ w₂ b c L₁ L₂ r x ↔ x=(M r).v) ∧
      ((9*K₁*L₁^2 ≤ 4*a ∨ 9*K₂*L₂^2 ≤ 4*a) → Unimodal M) := by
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
  intro cut
  cases cut with
  | inl h =>
    exact criterion hc hu z.mean v.s v.v v.w v.vpos st sv sw p.model.response q.model.response
      (geometry hc hu p.model p.geometry (cap ha eq h))
  | inr h =>
    have l : M=profile P V T W q.model.X p.model.X := funext (fun r => swap r _ _ _ _ _ _)
    rw [l]
    exact criterion hc hu z.mean v.v v.s v.w v.spos sv st sw q.model.response p.model.response
      (geometry hc hu q.model q.geometry (cap ha eq h))

/-- Direct statement in terms of the spatial mean. No scattering data,
boundary solutions, mixtures, Taylor bounds or rate derivatives as inputs. -/
theorem cutoff (hc : CompleteUnit R) (speed : Speed 1 w)
    (w₁speed : Speed L₁ w₁) (w₂speed : Speed L₂ w₂)
    (l₁ : 0 < L₁) (l₂ : 0 < L₂)
    (k₁ : ∀ t, Inside L₁ t → w₁ t ≤ K₁)
    (k₂ : ∀ t, Inside L₂ t → w₂ t ≤ K₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (cut : 9*K₁*L₁^2 ≤ 4*(b^2+c^2) ∨ 9*K₂*L₂^2 ≤ 4*(b^2+c^2)) :
    ∃ M : R → Jet R, Curve M ∧ Unimodal M ∧
      ∀ r, 0 ≤ r → ∀ x, Mean w w₁ w₂ b c L₁ L₂ r x ↔ x=(M r).v := by
  have h : 0 < b^2+c^2 := by
    have := sq_nonneg (a:=b)
    have := mul_pos hl hl
    grind
  obtain ⟨M,cv,s,t⟩ := certified hc speed ⟨hc,l₁,w₁speed,k₁⟩ ⟨hc,l₂,w₂speed,k₂⟩ hb hl unit
    h (fixed hc speed hb hl unit)
  exact ⟨M,cv,t cut,s⟩

#print axioms certified
#print axioms cutoff
end Short.Angle
