import SpecBessel
import HighArm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Segment
variable (p : Segment w L K)
theorem tiny (b : R) (h : 0<e) : ∃ n, b*p.tau n<e := by
  by_cases v : 0<b
  · let U := fun x => ∃ n, partialSum p.tau n=x
    obtain ⟨s,u,l⟩ := High.boundedLub p.complete U ⟨0,rfl⟩ (mul_pos p.len p.massPositive)
      (by rintro _ ⟨i,rfl⟩
          exact ⟨Count.sum_nn (fun j _ => le_of_lt (p.tauPos j)),p.traceBound i⟩)
    have a : ∃ i, s-e*b⁻¹<partialSum p.tau i := by
      apply Classical.byContradiction
      intro t
      have m := l (s-e*b⁻¹) (by
        rintro _ ⟨i,rfl⟩
        have : ¬s-e*b⁻¹<partialSum p.tau i := fun k => t ⟨i,k⟩
        grind)
      have := mul_pos h (inv_pos_iff.mpr v)
      grind
    obtain ⟨i,m⟩ := a
    have y := u _ ⟨i+1,rfl⟩
    rw [partialSum] at y
    have := mul_lt_mul_of_pos_left (show p.tau i < e*b⁻¹ by grind) v
    have := congrArg (fun z => z*e) (Field.inv_mul_cancel (a:=b) (by grind))
    exact ⟨i,by grind⟩
  have := mul_le_mul_of_nonneg_right (show b≤0 by grind) (le_of_lt (p.tauPos 0))
  exact ⟨0,by grind⟩

theorem escape (b : R) : ∃ n, b<p.poles n := by
  obtain ⟨n,e⟩ := p.tiny b p.bound
  exact ⟨n,(mul_lt_mul_iff_of_pos_right (p.tauPos n)).mp (by rw [p.poleTau]; exact e)⟩

theorem remSmall (X : Test L) (N : Nat) (h : 0<e) :
    ∃ n, N≤n ∧ -e<p.A (p.rem n) X ∧ p.A (p.rem n) X<e := by
  let b := 4*K*(p.A X X)^2
  have h' := mul_pos (mul_pos h h) (mul_pos h h)
  obtain ⟨i,k⟩ := p.tiny b h'
  let n := N+i
  have j : b*p.tau n ≤ b*p.tau i := mul_le_mul_of_nonneg_left
    (p.tauAnti (by unfold n; omega))
      (mul_nonneg (show 0≤4*K by have := p.bound; grind) sq_nonneg)
  have w := p.formA.cs (p.rem n) X
  have zz := YLow.product (sq_nonneg (a:=p.A (p.rem n) X)) sq_nonneg w w
  have g := mul_le_mul_of_nonneg_right (p.remNorm n) (sq_nonneg (a:=p.A X X))
  have v : ((p.A (p.rem n) X)^2)^2 ≤ b*p.tau n := by unfold b; grind
  have u : (p.A (p.rem n) X)^2 < e^2 := by
    by_cases a : e^2 ≤ (p.A (p.rem n) X)^2
    · have := YLow.product sq_nonneg sq_nonneg a a
      grind
    grind
  refine ⟨n,by unfold n; omega,?_,?_⟩
  · by_cases c : e ≤ -(p.A (p.rem n) X)
    · have := YLow.product (le_of_lt h) (le_of_lt h) c c; grind
    grind
  by_cases c : e ≤ p.A (p.rem n) X
  · have := YLow.product (le_of_lt h) (le_of_lt h) c c; grind
  grind

theorem remTelescopes (X : Test L) (n : Nat) :
    p.A (p.rem n) X + partialSum (fun i => p.A one (p.mode i)*p.A (p.mode i) X) n =
      p.A one X := by
  induction n with
  | zero => rw [p.remZ,partialSum]; grind
  | succ n ih =>
    rw [p.remS,p.addA,partialSum]
    grind

theorem expansion (X : Test L) (h : ∀ i, 0≤p.A one (p.mode i)*p.A (p.mode i) X) :
    High.Sum (fun i => p.A one (p.mode i)*p.A (p.mode i) X) (p.A one X) := by
  let f := fun i => p.A one (p.mode i)*p.A (p.mode i) X
  have grow : ∀ i, partialSum f i ≤ partialSum f (i+1) := by
    intro i; rw [partialSum]
    have b : 0≤f i := h i
    grind
  constructor
  · intro n
    change partialSum f n ≤ _
    by_cases l : p.A one X<partialSum f n
    · obtain ⟨j,u,k,_⟩ := p.remSmall X n (show 0<partialSum f n-p.A one X by grind)
      have := High.monot grow u
      have v : p.A (p.rem j) X+partialSum f j=p.A one X := p.remTelescopes X j
      grind
    grind
  intro y hy
  by_cases l : y<p.A one X
  · obtain ⟨j,_,_,k⟩ := p.remSmall X 0 (show 0<p.A one X-y by grind)
    have := p.remTelescopes X j
    have := hy j
    grind
  grind
#print axioms expansion
end Segment

end Short.RI
