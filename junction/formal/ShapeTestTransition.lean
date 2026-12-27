import ShortUnique
import Coexist
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short Coexist
namespace ShapeTest
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r p a h q μ B d T L y x k c t : R}
variable {M W : R → Jet R} {F : R → R → Jet R}

def gap (F : R → R → Jet R) (d y r : R) := (F y (d+r)).v-(F y 0).v

theorem touch (hc : CompleteUnit R) (tp : 0 < T) (lp : 0 < L)
    (st : Stable T L (gap F d)) (start : ∀ r, Inside L r → 0 < gap F d 0 r)
    (endp : ∃ r, Inside L r ∧ gap F d T r < 0) :
    ∃ y, 0 < y ∧ y < T ∧ (∀ r, Inside L r → 0 ≤ gap F d y r) ∧
      ∃ r, Inside L r ∧ gap F d y r = 0 := by
  let S := fun y => Inside T y ∧ ∀ r, Inside L r → 0 < gap F d y r
  obtain ⟨s,hs,ub,near⟩ := Coexist.sup hc tp S ⟨⟨le_refl _,le_of_lt tp⟩,start⟩ (fun _ t => t.1)
  have nn : ∀ r, Inside L r → 0 ≤ gap F d s r := by
    intro r hr
    by_cases c : gap F d s r < 0
    · obtain ⟨b,bp,w⟩ := st s r hs hr (by grind)
      obtain ⟨x,ex,hx⟩ := near b bp
      have up := ub x ex
      have n := (w x r ex.1 hr hx (by grind) (by grind) (by grind)).2 c
      have := ex.2 r hr
      grind
    grind
  obtain ⟨j,jp,jv⟩ := endp
  have lt : s < T := by have := nn j jp; have := hs.2; grind
  have fail : ∃ r, Inside L r ∧ gap F d s r = 0 := by
    apply Classical.byContradiction
    intro no
    have strict : ∀ r, Inside L r → 0 < gap F d s r := by
      intro r hr
      have := nn r hr
      by_cases e : gap F d s r = 0
      · exact False.elim (no ⟨r,hr,e⟩)
      grind
    obtain ⟨b,bp,u⟩ := tube hc lp st hs strict
    obtain ⟨e,ep,eb,el⟩ := smaller bp (show 0 < T-s by grind)
    have v : Inside T (s+e) := by have := hs.1; exact ⟨by grind,by grind⟩
    have := ub _ ⟨v,u (s+e) v (by grind) (by grind)⟩
    grind
  obtain ⟨r,hr,e⟩ := fail
  have h := start r hr
  have := hs.1
  exact ⟨s,by grind,lt,nn,r,hr,e⟩

def Two (M : R → Jet R) :=
  0 < (M 0).d ∧ ∃ r, 0 < r ∧ (M r).d=0 ∧ 0 < (M r).dd ∧
    ∀ x, 0 ≤ x → (M 0).v ≤ (M x).v ∧ ((M x).v=(M 0).v ↔ x=0 ∨ x=r)

theorem isolate (hc : CompleteUnit R) (dp : 0 < d) (lp : 0 < L)
    (w : Curve W) (m : Curve M) (kp : 0 < k)
    (low : ∀ x, 0 ≤ x → x ≤ d → (M 0).v+k*x ≤ (M x).v)
    (high : ∀ x, d+L ≤ x → (M 0).v < (M x).v)
    (up : ∀ x, d ≤ x → x ≤ d+L → 0 < (W x).v ∧ 0 < twist (W x) (M x))
    (mid : ∀ x, Inside L x → (M 0).v ≤ (M (d+x)).v)
    (tie : ∃ x, Inside L x ∧ (M (d+x)).v=(M 0).v) : Two M := by
  have deriv := m.diff.sub ((D.const k).mul D.id)
  have j := (deriv.well (x:=0) ⟨le_refl _,d,dp,by
    intro x xp _ xh; have := low x xp (by grind); grind⟩).1
  have nn (x : R) (xp : 0 ≤ x) : (M 0).v ≤ (M x).v ∧
      ((M x).v=(M 0).v → x ≠ 0 → d < x ∧ x < d+L ∧ (M x).d=0) := by
    have g (x : R) (xp : 0 ≤ x) : (M 0).v ≤ (M x).v := by
      by_cases l : x ≤ d
      · have := low x xp l; have := mul_nonneg (le_of_lt kp) xp; grind
      by_cases h : d+L ≤ x
      · exact le_of_lt (high x h)
      have t := mid (x-d) ⟨by grind,by grind⟩
      rwa [show d+(x-d)=x by grind] at t
    refine ⟨g x xp,?_⟩
    intro eq ne
    have xp' : 0 < x := by grind
    have := mul_pos kp xp'
    have l : d < x := by by_cases l : x ≤ d; have := low x xp l; grind; grind
    have u : x < d+L := by by_cases u : d+L ≤ x; have := high x u; grind; grind
    exact ⟨l,u,(m.diff.well ⟨xp,1,zero_lt_one,fun y yp _ _ => by dsimp only; rw [eq]; exact g y yp⟩).2 xp'⟩
  obtain ⟨z,i,e⟩ := tie
  have zp : 0 < d+z := by have := i.1; grind
  obtain ⟨ll,rr,zz⟩ := (nn _ (le_of_lt zp)).2 e (by grind)
  have a (x y : R) (p : d < x) (q : y < d+L) (xy : x < y) : sq W x*grad M x < sq W y*grad M y := by
    apply (Short.gain w m).strict hc (by grind) xy
    intro t l u
    have v := up t (by grind) (by grind)
    exact mul_pos v.1 v.2
  have v := up (d+z) (le_of_lt ll) (le_of_lt rr)
  refine ⟨by grind,_,zp,zz,positiveAtZeroDerivative v.1 v.2 zz,?_⟩
  intro x xp
  refine ⟨(nn x xp).1,?_,?_⟩
  · intro t
    by_cases ne : x=0
    · exact Or.inl ne
    obtain ⟨l,u,k⟩ := (nn x xp).2 t ne
    right
    rcases LinearOrder.trichotomy x (d+z) with c|c|c
    · have := a x _ l rr c; unfold grad at *; grind
    · exact c
    · have := a _ x ll u c; unfold grad at *; grind
  · intro e'; rcases e' with rfl|rfl <;> grind

#print axioms touch
#print axioms isolate
end ShapeTest
