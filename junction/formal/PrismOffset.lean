import PrismGrowth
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

theorem affineBack (hc : CompleteUnit R) (L : R) (ρ : R → R) :
    ∃ H h₁,Back L 0 ρ H h₁ := by
  refine ⟨fun t => L+(-1)*t, fun _ => -1,⟨Pr.affine hc L L (-1),?_⟩,by grind,rfl,?_⟩
  · rw [show (fun x => 0*ρ x*(L+ -1*x))=(fun _ => 0) by funext x; grind]
    exact Pr.const hc _
  intro x i; have := i.2; grind

theorem offsetRatio (hc : CompleteUnit R) (p : Shoot L ρ 1 0 U) (hr : 0<r) (l : r≤t)
    (e : (U r).v=1+r*x) (d : (U t).v=1+t*y) : (U r).v*y≤(U t).v*x := by
  obtain ⟨F,f,a,j⟩ := p.wave r hr
  obtain ⟨G,g,b,k⟩ := p.wave t (lt_of_lt_of_le hr l)
  obtain ⟨H,h₁,u⟩ := affineBack hc L ρ
  have o := le_of_lt p.len
  have z : Wave L 0 ρ 1 0 (fun _ => 1) (fun _ => 0) := by
    refine ⟨⟨Pr.const hc _,?_⟩,rfl,rfl,fun _ _ => zero_le_one⟩
    rw [show (fun x => 0*ρ x*1)=(fun _ => 0) by funext x; grind]
    exact Pr.const hc _
  have q := (cross hc a.ode u.ode).scale hc (t*G L)
  have v := (cross hc b.ode u.ode).scale hc (r*F L)
  have ht := lt_of_lt_of_le hr l
  have i := down (q.minus v hc) hc (le_refl _) o (le_refl _) (a:=0) (by
    intro x i m
    have y : Inside L x := ⟨i,m⟩
    have n := normalized a b hc p.speed p.len hr l p.data y
    have := mul_le_mul_of_nonneg_left n (mul_nonneg (mul_nonneg (le_of_lt hr) (le_of_lt ht))
      (mul_nonneg (le_trans zero_le_one (p.speed.floor _ y)) (u.sign _ y)))
    grind)
  rw [Wend (G:=F) u,Wend (G:=G) u,Wzero z a u hc o,Wzero z b u hc o,j,k,e,d] at i
  apply (mul_le_mul_iff_of_pos_left (mul_pos hr ht)).mp
  rw [e,d]; grind

theorem seriesMono {a : Nat → R} (h : Realizes a P) (v : ∀ i,0≤a i)
    (u : 0≤s) (l : s≤t) : (P s).v≤(P t).v := by
  apply (h.val s u).2
  intro n
  apply le_trans _ ((h.val t (le_trans u l)).1 n)
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    have y := mul_le_mul_of_nonneg_left (DiskProof.powWeak u l n) (v n)
    rw [Moments.partialSum,Moments.partialSum]
    unfold term at *; grind

end Prism
