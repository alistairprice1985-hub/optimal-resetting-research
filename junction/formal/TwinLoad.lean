import TwinData
import ClearLoad
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Twin
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat}

open Short.RI Short.Vol YLow

theorem scalarLoad (e₀ : Switch.BM.Exponential E)
    {s₀ : Segment (fun _ => h^2) X K} (d₀ : Solver s₀)
    (hp : 0<h) (z : 0<v) (m : h*speed v*X=u) :
    speed v*d₀.model.rho (rate v)=h*tan E u := by
  have a := Clear.loadRho e₀ d₀ hp (speedPos z)
  change speed v*d₀.model.rho (rate v)*Clear.C E (h*speed v) X=h*Clear.S E (h*speed v) X at a
  unfold Clear.C Clear.S at a
  rw [m] at a
  have p := congrArg (fun x:R => 2*E u*x) a
  have i := Field.mul_inv_cancel (show (2:R)≠0 by grind)
  have j : E u*E u=E (2*u) := by rw [←e₀.add,show u+u=2*u by grind]
  have k := e₀.inverse u
  have s : speed v*d₀.model.rho (rate v)*(E (2*u)+1)=h*(E (2*u)-1) := by
    have w : 2*E u*(speed v*d₀.model.rho (rate v)*(2⁻¹*(E u+E (-u))))=
        speed v*d₀.model.rho (rate v)*(2*2⁻¹)*(E u*E u+E u*E (-u)) := by grind
    have w₁ : 2*E u*(h*(2⁻¹*(E u-E (-u))))=h*(2*2⁻¹)*(E u*E u-E u*E (-u)) := by grind
    dsimp only at p
    rw [w,w₁,j,k,i] at p;grind
  have q := congrArg (fun x:R => h*x) (spec e₀ u)
  have y : 0<E (2*u)+1 := by have := e₀.pos (2*u);grind
  apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_right y).mp <;> grind

theorem combine (j : v*ρ=5000000000000000*x) (k : v*σ=10000000000000000*y)
    (P S V W : R) :
    v*(P+S*ρ+(V+W*(rate v*ρ))*σ)=combo v P S (2*V) (4*W) x y := by
  have a := congrArg (fun z:R => S*z) j
  have b₀ := congrArg (fun z:R => V*z) k
  have c := congrArg (fun z:R => v*W*ρ*σ*z) (rateId v)
  have u : v*W*(v*ρ)*(v*σ)=v*W*(5000000000000000*x)*(10000000000000000*y) :=
    by rw [j,k]
  unfold combo
  grind

theorem flat (hc : CompleteUnit R) (v : 0<X) (a : 1≤h^2) (u : h^2≤K) :
    Segment (fun _ => h^2) X K :=
  ⟨hc,v,⟨regularC _,fun _ _ => a⟩,fun _ _ => u⟩

theorem mass {s₀ : Segment (fun _ => h^2) X K} (d₀ : Solver s₀) :
    (d₀.model.X 0).v=h^2*X :=
  d₀.atZero.trans (lineI s₀.complete _ (endpoint (le_of_lt s₀.len)))
end Twin
