import OccTest
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys.Occ
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r a b c L K s e t x y m n q : R} {f g u v w h j : R → R}
variable {L₁ L₂ K₁ K₂ : R} {w₁ w₂ : R → R}
variable {bnd : R}
variable {F G U : Obs R}

theorem boundedOn.loosen (p : boundedOn L a f) (l : a ≤ b) : boundedOn L b f := by
  intro z h
  have := p z h
  grind

theorem edgeBound (hc : CompleteUnit R) (d : D f g) (hl : 0 ≤ L) :
    ∃ B, 0 < B ∧ boundedOn L B f := by
  obtain ⟨l,u,p⟩ := Vol.bounded hc d hl
  have := sq_nonneg (a:=l+1)
  have := sq_nonneg (a:=u-1)
  have := sq_nonneg (a:=l)
  have := sq_nonneg (a:=u)
  refine ⟨2+l^2+u^2,by grind,?_⟩
  intro x h
  have := p x h
  grind

theorem domainBound (hc : CompleteUnit R) (p : Domain w w₁ w₂ b c L₁ L₂ r F U G)
    (hb : 0 ≤ b) (lc : 0 ≤ c) (l₁ : 0 ≤ L₁) (l₂ : 0 ≤ L₂) :
    ∃ B, 0 < B ∧ Bound b c L₁ L₂ B F := by
  obtain ⟨n,pn,i⟩ := edgeBound hc p.pre.first hb
  obtain ⟨m,pm,j⟩ := edgeBound hc p.post.first lc
  obtain ⟨a,pa,k⟩ := edgeBound hc p.back.first l₁
  obtain ⟨d,pd,l⟩ := edgeBound hc p.side.first l₂
  exact ⟨n+m+a+d,by grind,i.loosen (by grind),j.loosen (by grind),
    k.loosen (by grind),l.loosen (by grind)⟩

/-- P t F represents the unabsorbed expectation of F at time t,
with the absorbed mass excluded. -/
def survival (P : R → Obs R → R) (t : R) := P t (constant 1)

/-- Weak stopped generator law. This is a specification of one-time
expectations, with the integral on every finite interval defined by
lower sums. No finite mean, survival transform or renewal formula is
postulated. -/
structure Law (w w₁ w₂ : R → R) (b c L₁ L₂ r : R) (P : R → Obs R → R) : Prop where
  start : survival P 0=1
  pos : ∀ t, 0 ≤ t → 0 ≤ survival P t
  dec : ∀ a t, 0 ≤ a → a ≤ t → survival P t ≤ survival P a
  bound : ∀ F B t, 0 ≤ t → 0 < B → Bound b c L₁ L₂ B F →
    -(B*survival P t) ≤ P t F ∧ P t F ≤ B*survival P t
  dynkin : ∀ F U G, Domain w w₁ w₂ b c L₁ L₂ r F U G → ∀ t, 0 ≤ t →
    Vol.Integral (fun s => P s G) t (P t F+(1-survival P t)*F.post c-F.pre 0)

/-- Total mean as the supremum of finite lower sums of the survival
function, with no use of spatial equations in this definition. -/
def Expected (P : R → Obs R → R) (x : R) : Prop :=
  (∀ t y, Vol.Lower (survival P) t y → y ≤ x) ∧
  (∀ v, (∀ t y, Vol.Lower (survival P) t y → y ≤ v) → x ≤ v)

theorem expected_unique {P : R → Obs R → R} (h : Expected P x) (k : Expected P y) : x=y :=
  le_antisymm (h.2 _ k.1) (k.2 _ h.1)

#print axioms domainBound
end Short.Phys.Occ
