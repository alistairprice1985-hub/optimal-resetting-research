import ClearData
import VariationFinal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments
namespace Clear
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z X L r p t m : R} {k n i : Nat} {E F f : R → R}
variable {M : Arbor.Matrix R}

variable {K : R}

theorem bare (hc : CompleteUnit R) (e : Switch.BM.Exponential E)
    (g : UniformMedium b c 0 0 K) (hz : 0<z) :
    C E z 1=1+z^2*g.meanTable hc 0 (z^2) := by
  have t := physical hc e g hz
  have u : C E z 0=1 := by
    have k := twiceC E z 0
    rw [Semiring.mul_zero,show -(0:R)=0 by grind,e.zero] at k
    grind
  unfold top bot at t
  rw [show (0:R)+0=0 by grind,show (0:R)-0=0 by grind,show (0:R)+1=1 by grind,u] at t
  grind

theorem increasing (hc : CompleteUnit R) (g : UniformMedium b c 0 0 K)
    (h : 0<t) : g.meanTable hc 1 t<0 := by
  obtain ⟨E,e⟩ := Switch.BM.existsExp hc
  have v := expansion hc e (1:R)
  obtain ⟨A,a,b₀⟩ := v.shifted hc
  have k : coeffs (1:R) 0=1 := by
    unfold coeffs
    rw [show 2*0=0 by omega,Semiring.pow_zero,Tower.fac]
    exact Field.mul_inv_cancel (by grind)
  have eq (x : R) (hx : 0<x) : A x=g.meanTable hc 0 x := by
    obtain ⟨z,hz,p⟩ := DiskProof.positiveRoot hc hx
    have j := b₀ z hz
    rw [bare hc e g hz,k,p] at j
    exact le_antisymm ((mul_le_mul_iff_of_pos_left hx).mp (by grind))
      ((mul_le_mul_iff_of_pos_left hx).mp (by grind))
  obtain ⟨G,d⟩ := v.entire.offset.derived.represent hc
  have p := (Prism.der (derive hc v.entire.offset a d)).unique ((g.solved hc).2 1 0 (by omega)) eq h
  rw [Semiring.natCast_succ,Semiring.natCast_zero] at p
  have low : 0<delta (shift (coeffs (1:R))) 0 := by
    unfold delta shift coeffs
    exact mul_pos (mul_pos (power_pos zero_lt_one _) (inv_pos_iff.mpr (Tower.pos _))) (cast_pos _)
  have := lt_of_lt_of_le low (d.low (le_of_lt h))
  grind

variable {τ : Nat → R}
structure Conclusion (m : Nat → R → R) : Prop where
  count : ∀ {n : Nat} {t : R} {τ : Nat → R}, Roots (Stationary m) n t τ → n≤2
  localUnique : ∀ {x y : R}, 0<x → 0<y → Prism.LocalMinimum (m 0) x →
    Prism.LocalMinimum (m 0) y → x=y

theorem empty (hc : CompleteUnit R) (g : UniformMedium b c 0 0 K) :
    Conclusion (g.meanTable hc) := by
  constructor
  · intro n t τ r
    by_cases h : 0<n
    · have a : g.meanTable hc 1 (τ 0)=0 := r.zero (i:=0) h
      have := increasing hc g (r.range 0 h).1
      grind
    omega
  intro x y hx hy l m
  have h := l.zero hx ((g.solved hc).2 1 0 (by omega))
  rw [Semiring.natCast_succ,Semiring.natCast_zero] at h
  have := increasing hc g hx
  grind

theorem conclusion (hc : CompleteUnit R) (g : UniformMedium b c x y K)
    (p : 0<x+y → Pattern (x+y) (x-y) (2*b-1)) :
    Conclusion (g.meanTable hc) := by
  by_cases h : 0<x+y
  · obtain ⟨_,_,_,_,_,_,_,v⟩ := fit hc g h (p h)
    exact ⟨fun r => v.count hc (g.solved hc).2 (fun _ _ => rfl) r,
      fun i j a b => v.localUnique hc i j a b⟩
  obtain ⟨_,_,_,d,e⟩ := g.lengths
  have a : x=0 := by grind
  have b : y=0 := by grind
  subst x y
  exact empty hc g

variable {u : Nat → R → R}

theorem Conclusion.level (q : Conclusion u) (hc : CompleteUnit R)
    (lad : ∀ n, Ladder u n) (roots : Roots (Variation.contact u r) n t τ) : n≤3 := by
  cases n with
  | zero => omega
  | succ n =>
    by_cases a : 0<n
    · obtain ⟨y,z,_⟩ := descend roots ((Variation.contactLadder lad r _).rolle hc t) a
      have := q.count (n:=n) (t:=t) (τ:=y) z
      omega
    omega

theorem Conclusion.globalUnique (q : Conclusion u) (i : 0<x) (j : 0<y)
    (l : ∀ t, 0<t → u 0 x≤u 0 t) (m : ∀ t, 0<t → u 0 y≤u 0 t) : x=y := by
  have localize (r : R) (h : 0<r) (v : ∀ t,0<t → u 0 r≤u 0 t) :
      Prism.LocalMinimum (u 0) r := by
    obtain ⟨d,t,p,_⟩ := smaller h h
    exact ⟨d,r+1,p,by grind,fun z _ a _=>v z (lt_of_lt_of_le t a)⟩
  exact q.localUnique i j (localize _ i l) (localize _ j m)

#print axioms conclusion
end Clear

