import PrismWave
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

variable {H J h₁ j₁' : R → R}

theorem Wzero (p : Wave L s ρ a b F f) (q : Wave L t ρ a b G g)
    (v : Back L s ρ H h₁) (hc : CompleteUnit R) (l : 0≤L) :
    wr G g H h₁ 0=F L := by
  rw [←invariant hc p v (show Inside L 0 from ⟨le_refl _,l⟩)]
  unfold wr
  rw [q.value,q.slope,p.value,p.slope]

theorem Wend (v : Back L s ρ H h₁) : wr G g H h₁ L=G L := by
  unfold wr; rw [v.value,v.slope]; grind

theorem Wave.increase (p : Wave L s ρ a b F f) (q : Wave L t ρ a b G g)
    (hc : CompleteUnit R) (v : Density L ρ) (hs : 0<s) (u : s≤t)
    (i : Inside L x) : F x≤G x := by
  by_cases z : x=0
  · rw [z,p.value,q.value]; exact le_refl _
  have y := i.2
  have l : 0<x := by have := i.1; grind
  have restrict (r A B) (w : Wave L r ρ a b A B) : Wave x r ρ a b A B :=
    ⟨⟨w.ode.value.restrict y,w.ode.deriv.restrict y⟩,w.value,w.slope,
      fun _ h => w.sign _ ⟨h.1,le_trans h.2 y⟩⟩
  obtain ⟨H,h₁,j⟩ := backward hc l (part v y) hs
  have k := down (cross hc (restrict _ _ _ q).ode j.ode) hc (le_refl _) (le_of_lt l)
    (le_refl _) (a:=0) (fun z i k =>
      mul_nonneg (mul_nonneg (mul_nonneg (by grind)
        (le_trans zero_le_one (v.floor _ ⟨i,le_trans k y⟩))) (q.sign _ ⟨i,le_trans k y⟩))
        (j.sign _ ⟨i,k⟩))
  rw [Wend j,Wzero (restrict _ _ _ p) (restrict _ _ _ q) j hc (le_of_lt l)] at k
  grind

theorem normalized (p : Wave L s ρ a b F f) (q : Wave L t ρ a b G g)
    (hc : CompleteUnit R) (v : Density L ρ) (l : 0<L) (hs : 0<s) (u : s≤t)
    (j : 0≤a) (i : Inside L x) : F L*G x≤G L*F x := by
  have o := endpoint (le_of_lt l)
  have a1 := p.sign L o
  have h := p.increase q hc v hs u o
  have w : Arbor.Edge L (fun x => G L*F x-F L*G x) (fun x => G L*f x-F L*g x) := by
    refine ⟨le_of_lt l,(p.ode.value.scale hc (G L)).minus (q.ode.value.scale hc (F L)) hc,
      _,s,(p.ode.deriv.scale hc (G L)).minus (q.ode.deriv.scale hc (F L)) hc,hs,?_⟩
    intro z j m
    have := mul_nonneg (mul_nonneg (le_of_lt hs)
      (show 0≤ρ z-1 by have := v.floor z j; grind)) (show 0≤F L*G z-G L*F z by grind)
    have := mul_nonneg (mul_nonneg (mul_nonneg (show 0≤t-s by grind)
      (le_trans zero_le_one (v.floor z j))) a1) (q.sign _ j)
    grind
  have e := (w.start hc (by intro k; grind)).2 (by
    rw [p.value,q.value]
    have := mul_le_mul_of_nonneg_right h j
    grind) x i
  grind

#print axioms normalized

end Prism
