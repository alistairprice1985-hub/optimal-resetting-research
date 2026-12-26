import SerialAffine
import Mean
import Compact
open Std Lean.Grind Lean.Grind.OrderedRing
namespace Upper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {p q dp dq : Fn R}
open Mixture Sharp

/-- Mean time for the serial phase law. The zero-rate value is computed
    directly from stage durations and the positive-rate value by renewal. -/
noncomputable def objective (a : R) (xs ys : List R) (t r : R) : R := by
  classical
  let weights := affine t xs ys
  exact if r = 0 then duration a weights else
    restartMean r (laplace a r (2*(2+r)⁻¹) weights)

theorem transfer {M : R → R} {a e t : R} {xs ys : List R}
    (m0 : M 0 = 1) (hd : duration a (affine t xs ys) = 1)
    (mp : ∀ r : R, 0 < r → M r =
      restartMean r (laplace a r (2*(2+r)⁻¹) (affine t xs ys)))
    (h : Model M (q t) e t n) : Model (objective a xs ys t) (q t) e t n := by
  classical
  have ev : ∀ r, 0 ≤ r → objective a xs ys t r = M r := by
    intro r hr
    by_cases hz : r = 0
    · subst r; simp [objective,hd,m0]
    · simp [objective,hz,mp r (by grind)]
  refine ⟨h.order,h.eps,h.pos,?_⟩
  intro r hr
  rw [ev r hr,ev 0 (by grind)]
  exact h.eq r hr

theorem attain (hc : CompleteUnit R) (hq : Poly m q dq)
    {M : R → R} {e t : R} (h : Model M (q t) e t n)
    (ht : 0 < t) (hs : 2*t < 1) : ∃ r, Minimizes M r :=
  globalMinimum h ht hs (polyCompact hc (Bridge.numerator e h.order) hq
    (by grind) (by grind) M h.pos h.eq)

/-- Full sharpness statement at N=m+3. There is one fixed serial generator
    and a single affine family of positive starting laws. We quantify the
    limit by relative error in the (N-2)nd power, uniformly over all optimizers. -/
theorem sharp (hc : CompleteUnit R) (m : Nat) :
    ∃ (a : R) (xs ys : List R), 0 < a ∧ xs.length=m+3 ∧ ys.length=m+3 ∧
     (∀ t : R, -1 ≤ t → t ≤ 1 →
       let ws := affine t xs ys
       ws.length=m+3 ∧ (∀ w ∈ ws, 0 < w) ∧ ws.sum=1 ∧ duration a ws=1) ∧
     (∀ t : R, -1 ≤ t → t ≤ 0 → ∀ r : R, 0 < r →
       objective a xs ys t 0 < objective a xs ys t r) ∧
     (∀ t : R, 0 < t → 2*t < 1 → ∃ r, Minimizes (objective a xs ys t) r) ∧
     (∀ u : R, 0 < u → ∃ δ : R, 0 < δ ∧ ∀ t r : R,
       0 < t → t < δ → Minimizes (objective a xs ys t) r →
       0 < r ∧ r < u ∧ -(u*t) ≤ ((m+1:Nat):R)*r^(m+1)+r^(m+1)-t ∧
       ((m+1:Nat):R)*r^(m+1)+r^(m+1)-t ≤ u*t) := by
  let e := ((16:R)^(m+2))⁻¹
  let a := 1+(-1:R)^(m+1)*e
  obtain ⟨_,ha,_⟩ := Serial.prepare (R:=R) m
  obtain ⟨q,dq,xs,ys,hq,h0,lx,ly,fam⟩ := Serial.affineFamily (R:=R) m
  have ho := zero_lt_one (R:=R)
  have aux : ∀ t : R, -1 ≤ t → t ≤ 1 → duration a (affine t xs ys)=1 ∧
      Model (objective a xs ys t) (q t) e t (m+1) := by
    intro t lo hi
    obtain ⟨M,h,m0,_,_,norm,mp,law⟩ := fam t lo hi
    have hd := meanOne m ha norm law
    exact ⟨hd,transfer m0 hd mp h⟩
  refine ⟨a,xs,ys,ha,lx,ly,?_,?_,?_,?_⟩
  · intro t lo hi
    obtain ⟨_,_,_,l,p,s,_⟩ := fam t lo hi
    exact ⟨l,p,s,(aux t lo hi).1⟩
  · intro t lo hi r hr
    exact zeroStrict (aux t lo (by grind)).2 hi hr
  · intro t ht hs
    exact attain hc hq (aux t (by grind) (by grind)).2 ht hs
  · intro u hu
    obtain ⟨η,hη,bound⟩ := Bridge.asymptotic hq h0 (m+1) u hu
    obtain ⟨δ,hd,de,dl⟩ := smaller hη ho
    refine ⟨δ,hd,?_⟩
    intro t r ht ht' hmin
    obtain ⟨h1,h2,h3,h4⟩ := bound t e r _ ht (by grind) (aux t (by grind) (by grind)).2 hmin
    exact ⟨h1,h2,by grind,by grind⟩

#print axioms sharp
end Upper
