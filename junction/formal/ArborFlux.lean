import ArborLadder
import ArborArm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {W : Tree R}

theorem fluxEdge (p : Poisson L s ρ u F f) (hc : CompleteUnit R)
    (hs : 0<s) (hl : 0<L) (w : ∀ x, Inside L x → ρ x ≤ K)
    (v : F 0=0) (y : f L=0) (z : Nonneg L F)
    (a : 0≤A) (q : Nonneg L (dist A u)) :
    0≤f 0 ∧ f 0≤L*(K*A) := by
  have r := down p.slope hc (le_refl _) (le_of_lt hl) (le_refl _) (a:= -(K*A))
    (fun x x1 x2 => by
      have i : Inside L x := ⟨x1,x2⟩
      have j := le_trans zero_le_one (p.floor x i)
      have := mul_nonneg j (q x i)
      have := mul_nonneg j (mul_nonneg (le_of_lt hs) (z x i))
      have := mul_le_mul_of_nonneg_right (w x i) a
      unfold dist at *
      grind)
  exact ⟨rightDerivative hc hl p.position p.slope z v,by grind⟩

theorem Equation.zero {U V H : Tree R} (p : Equation 0 b d e s W U V H) :
    V.side 0=0 := p.joined.fork.2.symm.trans p.target

def Family.armJet (a : Family 0 b d e W) (i : Nat) (s : R) :=
  (a.Q s (i+1)).side 0

theorem Family.armLadder (a : Family 0 b d e W) (hc : CompleteUnit R)
    (hl : 0<e) (ρ : Density e W.side)
    (n : Nat) : Moments.Ladder a.armJet n := by
  intro i _ x h
  obtain ⟨B,k,u⟩ := a.taylor hc h i
  obtain ⟨K,m,l⟩ := ρ.variation.bound
  let A := x⁻¹^(i+2)
  let Y := B+((i:R)+1)*A
  have p : 0<Y := by
    have := mul_pos (show 0 < (i:R)+1 by have := Moments.cast_nn (R:=R) i; grind)
      (show 0<A from Moments.power_pos (inv_pos_iff.mpr h) _)
    unfold Y
    grind
  apply extract (mul_pos (mul_pos hl m) p) h
  intro t w
  have g := a.series _ h
  have px : 0<x+t := by grind
  have r := a.series _ px
  have eq := (r.eqn i).remainder (g.eqn i) (g.eqn (i+1)) hc (i:R)
  have q := (u t w).add ⟨g.nn hc h (i+2),g.bound hc h (i+2)⟩
    (by have := Moments.cast_nn (R:=R) i; grind) (le_refl Y)
  have v := fluxEdge eq.side hc px hl (fun z j => (l z j).2) eq.zero eq.reflecting.2
    (eq.pos hc px q.1).2.2.2 (mul_nonneg (le_of_lt p) (sq_nonneg (a:=t))) q.2.2.2.2
  dsimp only [Family.armJet,remT,remainder] at v ⊢
  rw [Semiring.natCast_succ]
  grind

#print axioms Family.armLadder

end Arbor
