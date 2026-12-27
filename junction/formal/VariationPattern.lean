import VariationTilt
import VariationCross
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Variation
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z r s t u w q : R} {n k i j : Nat}
variable {a c b v l : Nat→R} {A C B f g h : R→R} {X Y Z E m : Nat→R→R}
theorem mono {fN : Nat→R} (g : ∀ j,i≤j → fN j<fN (j+1)) {a b : Nat} (ha : i≤a) (j : a≤b) : fN a≤fN b := by
  induction b with
  | zero => rw [show a=0 by omega];exact le_refl _
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e];exact le_refl _
    exact le_trans (ih (by omega)) (le_of_lt (g b (by omega)))

theorem Series.strict (p : Series a c b X Y) (o : Data a c b v A C B f)
    (i : Nat) (l : 1≤i) (j : v i<v (i+1)) : Cross X Y i := by
  have up (k : Nat) (h : i≤k) : v k<v (k+1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : i=k+1
      · rw [←e];exact j
      exact o.pattern k (by omega) (le_of_lt (ih (by omega)))
  have m (r : Nat) (hr : i≤r) (x : R) (hx : 0<x) : 0<osc X Y r x := by
    have h := p.tilted o r (t:=1) (by
      intro a b ha e
      rw [Semiring.one_mul,Semiring.one_mul]
      exact mono up (by omega) e) (by rw [Semiring.one_mul,Semiring.one_mul];exact up r hr) hx
    rw [Semiring.one_mul] at h;exact h
  exact ⟨fun x hx _=>m _ (by omega) x hx,fun x y hx hy _=>m _ (le_refl _) y (lt_trans hx hy)⟩

theorem Series.cross (p : Series a c b X Y) (o : Data a c b v A C B f)
    (hc : CompleteUnit R) : Cross X Y 1 := by
  by_cases e : ∃ i,1≤i ∧ v i<v (i+1)
  · obtain ⟨i,l,j⟩ := e
    have h (n r : Nat) (a : r+n=i) (b : 1≤r) : Cross X Y r := by
      induction n generalizing r with
      | zero => rw [show r=i by omega];exact p.strict o i l j
      | succ n ih =>
        by_cases e : v r<v (r+1)
        · exact p.strict o _ b e
        exact (p.smooth o hc).lift hc (ih (r+1) (by omega) (by omega)) (p.sign o _ (by grind))
    exact h (i-1) 1 (by omega) (by omega)
  have u (i : Nat) (j : 1≤i) : -v i< -v (i+1) := by
    by_cases h : v i≤v (i+1)
    · exact False.elim (e ⟨i+1,by omega,o.pattern i j h⟩)
    grind
  have s (x : R) (hx : 0<x) (q : 0≤osc X Y 1 x) : False := by
    have h := p.tilted o 1 (t:= -1) (by
      intro j k i l
      have := mono (fN:=fun j=> -v j) u i l
      grind) (by have := u 1 (by omega);grind) hx
    grind
  exact ⟨fun x hx q=>False.elim (s x hx q),fun x _ hx _ q=>False.elim (s x hx q)⟩
end Variation
