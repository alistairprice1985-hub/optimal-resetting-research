import ShapeTestTransition
import ShapeTestMargin
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short Coexist
namespace ShapeTest
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r p a h q μ B d T L y x k c t : R}
variable {W U : R → Jet R} {F : R → R → Jet R}

/-- Finite inequalities for the one-band construction, in units of the long mass.
The parameter ranges from 0 to T, with actual band factor θ(y).
The middle interval of rates is [d,d+L]. -/
structure Frame (T d L : R) (W U : R → Jet R) (F : R → R → Jet R) where
  axis : 0 < T
  cut : 0 < d
  span : 0 < L
  μ : R
  B : R
  p : R
  a : R
  Z : R
  ζ : R
  θ : R → R
  q : R → R
  ε : R
  e : R
  rate0 : R
  test : Inside L rate0
  ap : 0 ≤ a
  excess : a < p
  bp : 0 < B
  mp : 0 ≤ μ
  zp : 0 < ζ
  th : ∀ y, Inside T y → 0 < θ y
  endθ : θ T=1-4*ζ
  qp : ∀ y, Inside T y → 0 ≤ q y
  upper : ∀ y, Inside T y → q y ≤ B*(1-3*ζ)
  cutoff : (p-a)*d ≤ 2*ζ
  absorb : ∀ y, Inside T y → μ*p*(1+q y*d)<B*ζ
  curves : ∀ y, Inside T y → Curve (F y)
  path : Curve W
  stable : Stable T L (gap F d)
  base : ∀ y, Inside T y → (F y 0).v=Z+μ+1
  point : ∀ y, Inside T y → ∀ r, 0 ≤ r →
    Point μ B p (q y) a r (W r).v Z (F y r).v
  far : ∀ y, Inside T y → ∀ r, d+L ≤ r →
    (Z+μ+1)*(1+r*p)*(1+r*q y)<B*r*(W r).v
  signs : ∀ r, d ≤ r → r ≤ d+L → 0 < (W r).v ∧ 0 ≤ (W r).d
  tail : ∀ r, d ≤ r → r ≤ d+L → YLow.Tail (U r)
  law : ∀ r, d ≤ r → r ≤ d+L → Stieltjes 1 p r (U r).v
  err : ∀ y, Inside T y → ∀ r, d ≤ r → r ≤ d+L →
    Close (θ y) ε (W r) (U r) (F y r)
  small : ∀ r, d ≤ r → r ≤ d+L →
    ((W r).v+2*(W r).d)*ε < (W r).v*(W r).dd*(U r).v
  initialBound : ∀ r, d ≤ r → r ≤ d+L → (θ 0+e)*(1+r*p)<(W r).v
  initialErr : ∀ r, Inside L r →
    (W (d+r)).v*(U (d+r)).v-e ≤ θ 0*(1+gap F d 0 r)
  lastBound : (W (d+rate0)).v*(U (d+rate0)).v ≤ 1-8*ζ
  lastErr : θ T*(1+gap F d T rate0) ≤ (W (d+rate0)).v*(U (d+rate0)).v+3*ζ

namespace Frame
variable (s : Frame T d L W U F)
include s

theorem pp : 0 ≤ s.p := le_trans s.ap (le_of_lt s.excess)

theorem start (r : R) (l : Inside L r) : 0 < gap F d 0 r := by
  have dp := s.cut
  obtain ⟨u,v⟩ := l
  have i : d ≤ d+r := by grind
  have j : d+r ≤ d+L := by grind
  have r0 : 0 ≤ d+r := by grind
  have low := s.initialBound _ i j
  have law := s.law _ i j
  have k := mul_le_mul_of_nonneg_left (jensen law r0 s.pp)
    (le_of_lt (s.signs _ i j).1)
  have den : 0 < 1+(d+r)*s.p := by have := mul_nonneg r0 s.pp; grind
  have th := s.th 0 ⟨le_refl _,le_of_lt s.axis⟩
  have a : s.θ 0+s.e < (W (d+r)).v*(U (d+r)).v := by
    apply (mul_lt_mul_iff_of_pos_right den).mp
    grind
  have := s.initialErr r ⟨u,v⟩
  apply (mul_lt_mul_iff_of_pos_left th).mp; grind

theorem finish : gap F d T s.rate0 < 0 := by
  have hp := s.th T ⟨le_of_lt s.axis,le_refl _⟩
  have := s.lastErr
  have := s.lastBound
  have := s.zp
  have := s.endθ
  apply (mul_lt_mul_iff_of_pos_left hp).mp; grind

theorem sharp (hc : CompleteUnit R) : ∃ y, 0 < y ∧ y < T ∧ Two (F y) := by
  obtain ⟨z,zp,zt,m,r,i,tie⟩ := touch hc s.axis s.span s.stable s.start ⟨_,s.test,s.finish⟩
  have zi : Inside T z := ⟨le_of_lt zp,le_of_lt zt⟩
  obtain ⟨c,cp,ck⟩ := margin s.bp (s.qp z zi) s.cut s.cutoff (s.upper z zi) (s.absorb z zi)
  refine ⟨z,zp,zt,isolate hc s.cut s.span s.path (s.curves z zi) cp ?_ ?_ ?_ ?_ ?_⟩
  · intro x xp xd
    rw [s.base z zi]
    exact (s.point z zi x xp).low xp s.pp (s.qp z zi) s.ap (le_of_lt s.excess) s.bp s.mp xd cp ck
  · intro x xl
    have xp : 0 ≤ x := by have := s.cut; have := s.span; grind
    rw [s.base z zi]
    exact (s.point z zi x xp).high xp s.pp (s.qp z zi) s.mp (s.far z zi x xl)
  · intro x a b
    have xp : 0 ≤ x := by have := s.cut; grind
    have j := s.signs x a b
    exact ⟨j.1,keep j.1 j.2 (stPos (s.law x a b) zero_lt_one xp s.pp) (s.tail x a b)
      (s.th z zi) (s.err z zi x a b) (s.small x a b)⟩
  · intro x l
    have := m x l; unfold gap at *; grind
  · exact ⟨r,i,by unfold gap at *; grind⟩

#print axioms sharp
end Frame
end ShapeTest
