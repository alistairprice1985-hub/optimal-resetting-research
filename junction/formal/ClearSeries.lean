import ClearCos
import ClearNumbers
import ClearExpansion
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments
namespace Clear
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z X L r p t m : R} {k n i : Nat} {E F f : R → R}
variable {M : Arbor.Matrix R}


theorem lengthExpansion (hc : CompleteUnit R) (e : Switch.BM.Exponential E) (l : 0≤L) :
    Expansion (coeffs L) (fun z => C E z L) := by
  have s : Density L (fun _ => (1:R)) := ⟨regularC _,fun _ _ => le_refl _⟩
  obtain ⟨U,V,p⟩ := regPair hc l s
  have h := p.cos.entire (endpoint l)
  have r := p.cos.represent hc p.cos (endpoint l)
  rw [seriesEq hc s l] at h r
  refine ⟨h,?_⟩
  intro z hz
  obtain ⟨u,v,m,_,q,_,i,_⟩ := RI.frame l p (sq_nonneg (a:=z))
  have t := (evaluate hc e hz l (Arbor.homogeneousEdge m)).1
  rw [q,i] at t
  have w : C E z L=U (z^2) L :=
    le_antisymm ((mul_le_mul_iff_of_pos_left hz).mp (by grind))
      ((mul_le_mul_iff_of_pos_left hz).mp (by grind))
  rw [w]
  exact r (z^2) sq_nonneg

theorem expansion (hc : CompleteUnit R) (e : Switch.BM.Exponential E) (L : R) :
    Expansion (coeffs L) (fun z => C E z L) := by
  by_cases l : 0≤L
  · exact lengthExpansion hc e l
  have v := lengthExpansion hc e (show 0≤ -L by grind)
  rw [coeffsNeg,show (fun z => C E z (-L))=(fun z => C E z L) by funext z; rw [evenC]] at v
  exact v

def plus (E : R → R) (a d p z : R) :=
  C E z (a+1)+C E z (a+1)+C E z (a+1)+C E z (d+1)+C E z (d+p)
def minus (E : R → R) (a d p z : R) :=
  C E z (a+p)+(C E z a+C E z d+(C E z a+C E z d))
def base (E : R → R) (a d z : R) := C E z a+C E z d+(C E z a+C E z d)

theorem expansions (hc : CompleteUnit R) (e : Switch.BM.Exponential E) (a d p : R) :
    Expansion (left a d p) (plus E a d p) ∧
    Expansion (right a d p) (minus E a d p) ∧
    Expansion (bottom a d) (base E a d) := by
  have u := expansion hc e (a+1)
  have v := (expansion hc e a).add hc (expansion hc e d)
  have w := v.add hc v
  exact ⟨(((u.add hc u).add hc u).add hc (expansion hc e (d+1))).add hc (expansion hc e (d+p)),
    (expansion hc e (a+p)).add hc w,w⟩
end Clear

