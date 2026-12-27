import FixedEndDisk
import OpticJoinLower
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge Moments
open Short.Vol Short.RI Correct.Barrier
namespace Optical.Taper.End
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C' D H K L M X Y Z δ α β γ ε κ ℓ T P q Δ : R}
variable {j i n m k N : Nat} {f g F G w₀ w₁ E₀ : R → R} {p l τ : Nat → R}
{G₀ : Join.Grid E₀ n z d s L ε}

open Lattice
variable {js : List (Tile R)}
abbrev Virtual (G : Join.Grid E₀ n z d s L ε) (p : Nat → R) (B X : R) (js : List (Tile R)) :=
    Installed (synth G.a (mask d p) (2*n+1)) G.N 1
      (E₀ (-2*(G.h*d))) (E₀ (2*(G.h*d))) G.k B (X+1) (1024*B) js

theorem finiteMasked
    (hp : Deck (2*n) (64*z) p) (plan : Virtual G₀ p B X js)
    (fit : EndFitted B T (X-width js) js w₀)
    (room : width js ≤ X) (speed : 1 ≤ T)
    (bl : 1 ≤ B) (l : 2 ≤ d*L) (v : ε*2^(120*n) ≤ 1)
    (t : 120*(n:R)*d ≤ s) :
    Lens.Accuracy B d X 1 (Lens.tolerance n) w₀ (mask d p) (2*n+1) := by
  obtain ⟨V,i,j⟩ := Lens.vanishes hp.1 G₀.setup.dp
  exact endInstall G₀.setup
    (covered hp (le_of_lt G₀.setup.dp) G₀.d1 G₀.hn G₀.zp)
    zero_le_one (le_refl _) (by grind) l bl G₀.kp i j plan fit speed room
    (le_of_lt G₀.ep) v (Lens.enoughCells G₀ t)

theorem finiteHigh
    (hp : Deck (2*n) (64*z) p) (plan : Virtual G₀ p B X js)
    (fit : EndFitted B T (X-width js) js w₀)
    (room : Δ ≤ X-width js) (step : 0 < Δ) (bl : 1 ≤ B)
    (speed : 256*B ≤ T) (sup : 16*e*B ≤ Δ*T)
    {seg : Segment w₀ X T} (sol : Solver seg)
    (l : 1≤x) (cut : 1≤e*x) (j : x≤L) (hr : 0≤r) (eq : r*B=x^2-1)
    (f : x*d*(1-y)=1+y) :
    (x-1)*(1+(1+y)*Taper.read p (2*n) y)-ε*(x-1)≤r*sol.model.rho r := by
  obtain ⟨v,gv,ev⟩ := Join.anchor G₀.setup.dp hp.1
  have g := covered hp (le_of_lt G₀.setup.dp) G₀.d1 G₀.hn G₀.zp
  have u : real y*(real 1+real d*real x)=real d*real x-real 1 := by
    apply Bridge.ext <;> simp <;> grind

  have tail : Segment (fun _ => T) (X-width js) T :=
    ⟨seg.complete,by grind,⟨regularC _,fun _ _ => by grind⟩,fun _ _ => le_refl _⟩
  obtain ⟨q₀⟩ := solverExists tail
  obtain ⟨F,i1,i2,i3,i4⟩ := sol.traces hr
  obtain ⟨H,j1,j2,j3,_⟩ := q₀.traces hr
  have trace : Trace (fun _ => T) (X-width js) T r (q₀.f r).val H :=
    ⟨tail,hr,j1,j2,j3⟩
  have eqx : width js+(X-width js)=X := by grind
  have m := interval seg.complete G₀.setup g l j u gv ev zero_le_one plan.certificate fit
    (fun _ _ _ => rfl) room step (by grind) speed sup cut plan.plan
    (F:=(sol.f r).val) (G:=F) (by rw [eqx];exact i1) trace i2 (by rw [eqx];exact i3) eq
  rw [maskAt hp.1,Join.transfer f] at m
  rw [←i4]
  unfold Taper.read
  grind

#print axioms finiteMasked
#print axioms finiteHigh
end Optical.Taper.End
