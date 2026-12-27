import RobustRates
import RobustLayer
import RobustArm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Robust
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
namespace Scales
variable (p : Scales k b K q N Z)
include p


theorem hollow (l : i<k) (y : θ i=1) (h : 5*Z (i+1)≤x)
    (u : x≤N*Z (i+1)) : N*stack Z N K k θ x=K := by
  have a : Hit Z N i x := by unfold Hit;have := p.pos (i+1);grind
  unfold stack
  rw [p.present l a,y]
  have := congrArg (fun t:R => K*t) (Field.mul_inv_cancel (show N≠0 by have := p.np;grind))
  grind

theorem quiet (a : Quiet Z K k θ r) (l : 0<D) (d₀ : D=b ∨ K*r*D^2=1)
    (small : K*r*D^2≤1) (r₀ : 0≤r) (j : D≤x) (t : x≤2*D) :
    stack Z N K k θ x=K := by
  unfold stack
  by_cases v : ∃ i, i<k ∧ Hit Z N i x
  · obtain ⟨i,i₀,H⟩ := v
    rw [p.present i₀ H]
    have y := p.span H
    have s : D<Z i := by grind
    have m := p.bound i
    have e : K*r*D^2=1 := by grind
    have z : 0<r := by
      by_cases c : r=0
      · rw [c] at e; grind
      grind
    have u : Z (i+1)<D := by unfold Hit at H;have := p.pos (i+1);grind
    have v₁ := mul_lt_mul_of_pos_left (sqStrict l s) (mul_pos p.kp z)
    have v₂ := mul_lt_mul_of_pos_left (sqStrict (p.pos _) u) (mul_pos p.kp z)
    rw [a i i₀ ⟨high_rate p.kp (p.pos _) z (by grind),
      low_rate p.kp (p.pos _) (by grind)⟩]; grind
  rw [p.absent (x:=x) (n:=k) (fun i u t => v ⟨i,u,t⟩)];grind

theorem selectD (hc : CompleteUnit R) (hr : 0≤r) :
    ∃ D, 0<D ∧ D≤b ∧ (D=b ∨ K*r*D^2=1) ∧ K*r*D^2≤1 := by
  by_cases a : K*r*b^2≤1
  · exact ⟨b,p.left,le_refl _,.inl rfl,a⟩
  have m : 0<r := by
    by_cases l : r=0
    · rw [l] at a; grind
    grind
  have j := mul_pos p.kp m
  obtain ⟨D,i,l⟩ := DiskProof.positiveRoot hc (inv_pos_iff.mpr j)
  have d : K*r*D^2=1 := by rw [l,Field.mul_inv_cancel (by grind)]
  have u : D≤b := by
    by_cases v : b<D
    · have := mul_lt_mul_of_pos_left (sqStrict p.left v) j;grind
    grind
  exact ⟨D,i,u,.inr d,by grind⟩

theorem trough (l : i<k) (h : θ i=1) (fit : 2*b≤L)
    (a : Trace (stack Z N K k θ) L K r ρ f g)
    (eq : 4*K*r*N*(Z (i+1))^2=1) : ρ≤10*K*Z (i+1) := by
  have := p.ratio i;have := p.bound i;have := p.left
  exact a.top (p.pos _) (by have := p.big;grind : 5≤N) (by grind)
    eq (fun _ x y => p.hollow l h x y)

theorem cliff (a : Quiet Z K k θ r) (l : 0<D) (db : D≤b) (d₀ : D=b ∨ K*r*D^2=1)
    (small : K*r*D^2≤1) (fit : 2*b≤L) (t : Trace (stack Z N K k θ) L K r ρ f g) :
    K*D≤3*ρ :=
  t.bottom l (by grind) small (fun _ j y => p.quiet a l d₀ small t.rate j y)
end Scales
end Robust
