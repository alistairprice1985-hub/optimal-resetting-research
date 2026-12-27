import BackdropSizes
import BackdropCosts
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {L : R} {ρ : R → R} {U V : R → YLow.Jet R}

open Short.Taylor
namespace Backdrop
variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R} {P : R → YLow.Jet R}
variable {α β : Nat → R} {f g h : Map R} {u v' q q' : C R} {W H : R}
open Witness (Size J2)
variable {μ ω : Nat → R} {F G : Triple R}
theorem termEst (p : Pool μ ω s K U) (h : Window t s A u)
    (v₀ : ∀ m,0<m → m+s≤A^3*mag (real m+u))
    (c : Controlled (F.atPoint u) A x e y (u-real s)) (i : Nat) :
    Size A 86 (charge μ ω s x e y i) (mixed F μ ω u i) := by
  obtain ⟨f,g,k,l,m⟩ := openFact h (p.pos i) (v₀ _ (p.pos i))
  have a : 0<μ i+s := by have := h.ref; have := p.pos i; grind
  obtain ⟨j,v⟩ := denId a f
  have r := rewritePiece (F.atPoint u) (Pole.freq μ ω s i) _ _ f v (real (ω i))
    (by apply Bridge.ext <;> simp [Pole.freq] <;> grind)
  exact Eq.mpr (congrArg (Size A 86 (charge μ ω s x e y i)) r)
    (expandedBound c h.budget k l m g j (p.mid i))

theorem estimateAll (p : Pool μ ω s K U) (h : Window t s A u)
    (v₀ : ∀ m,0<m → m+s≤A^3*mag (real m+u))
    (c : Controlled (F.atPoint u) A x e y (u-real s))
    (q : ∀ n,Moments.partialSum (charge μ ω s x e y) n≤B) :
    Size A 86 B (op F (prod F (poles μ ω)) u) := by
  have k := pieces (p.regular (u:=u) (fun i => (openFact h (p.pos i) (v₀ _ (p.pos i))).1)) F
  unfold Size
  rw [←Semiring.one_mul (mag _)]
  apply k.limit.bound zero_lt_one
  intro n
  rw [Semiring.one_mul]
  have r : Moments.partialSum (fun i => mag (mixed F μ ω u i)) n ≤
      Moments.partialSum (fun i => A^86*charge μ ω s x e y i) n :=
    Count.sum_mono (fun i _ => termEst p h v₀ c i)
  rw [Count.sum_scale] at r
  exact le_trans r (mul_le_mul_of_nonneg_left (q n) (High.pow_nn (by have := h.budget; grind) 86))

theorem wide (p : Pool μ ω s K U) (h : Window t s A u)
    (v₀ : ∀ m,0<m → m+s≤A^3*mag (real m+u)) (j : Mid F s x e y)
    (m : Mid G s a b c) (i : op F (full F G μ ω) (real s)=real z)
    (d : Controlled (F.atPoint u) A x e y (u-real s))
    (k : Size A 9 b (G.d u)) (q : Size A 9 c (G.dd u)) :
    mag (op F (full F G μ ω) u)≤A^100*z := by
  have r := h.ref
  have n := h.budget
  have l : 0≤s := by grind
  have g : ∀ n,Moments.partialSum (charge μ ω s x e y) n≤z-(x*c+2*e*b) :=
    fun n => by have := baseBound p l j m i n; grind
  have a := estimateAll p h v₀ d g
  have nn := baseNN p l j m i
  have v := (firstBound d k q).weaken (by grind) (show 18≤86 by omega) (le_refl _)
    (by have := mul_nonneg j.a m.c; have := mul_nonneg j.b m.b; grind)
  have z₀ := mul_le_mul_of_nonneg_right
    (High.pow_mono (show 1≤A by grind) (show 86≤100 by omega)) nn
  rw [separate]
  exact le_trans (magAdd _ _) (by unfold Size at v a; grind)
#print axioms wide
end Backdrop
end Prism
