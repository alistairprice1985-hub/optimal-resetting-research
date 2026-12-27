import FixedEndParameters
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
variable {mode : Boundary.Design R} {G₀ : Join.Grid E₀ n z d s L ε}

open Lens
variable {w : R → R} {K' : R}

theorem physicalFloor (p : Segment w L K) (i : 1≤2*b) (f : ∀x,0≤x → 4≤w x) (e : b*X=L)
    (u : b^2*K≤K') : Segment (physical b w) X K' := by
  have jp : 0<b := by grind
  have j := square jp
  have y := powWeak zero_le_one i 2
  have z (x : R) (h : Inside X x) : Inside L (b*x) :=
    ⟨mul_nonneg (le_of_lt jp) h.1,by rw [←e];exact mul_le_mul_of_nonneg_left h.2 (le_of_lt jp)⟩
  refine ⟨p.complete,?_,⟨(expandReg p.speed.variation jp e).scale (b^2),?_⟩,?_⟩
  · apply (mul_lt_mul_iff_of_pos_left jp).mp;rw [e,Semiring.mul_zero];exact p.len
  · intro x h
    have := mul_le_mul_of_nonneg_left (f _ (z _ h).1) (le_of_lt j)
    unfold physical;grind
  intro x h
  exact le_trans (mul_le_mul_of_nonneg_left (p.upper _ (z _ h)) (le_of_lt j)) u

theorem doubleCost {x y z : Bridge.C R} (i : 0≤c) (u : c≤2)
    (a : mag (real c*x-z)≤r) (b : mag (x-y)≤s) : mag (real c*y-z)≤r+2*s := by
  have m:= magSub (real c*x-z) (real c*(x-y))
  rw [show real c*x-z-real c*(x-y)=real c*y-z by apply Bridge.ext <;>simp <;>grind,
      magMul,magReal i] at m
  have :=mul_le_mul_of_nonneg_right u (magNN (x-y))
  grind

theorem doubleAccuracy {ξ : R} {p₀ : Nat → R} (p : Segment w₀ X K) (q : Segment w₁ X K)
    (o : 0<d) (l : 32*d≤1) (k : 0<B) (i : 80≤B*d^2)
    (j : Envelope L X K e ε) (h : nearWeight X e w₀ w₁) (a : 0≤c) (b : c≤2)
    (s : Accuracy B d X c ξ w₀ p₀ m) :
    Accuracy B d X c (ξ+2*ε) w₁ p₀ m := by
  intro u z t F G h₁ x y
  obtain ⟨P,Q,g,f,v⟩:=neumann p.complete (le_of_lt p.len) p.speed k t.acc
  have w:=pairLimit (reroute g) (reroute h₁) p q (t.nonnegative k) v f y x h (le_of_lt j.ep)
  have r:=j.cost (magNN (Lens.rate B z)) (by have :=t.cap o l k i;grind)
  have m:=doubleCost a b (s u z t P Q g f v) (le_trans w r)
  have ep : 0≤ε:=le_trans (magNN _) (le_trans w r)
  have :=mul_le_mul_of_nonneg_right (show 1≤mag z by have :=t.control;grind) ep
  grind (ematch := 0)


theorem smoothDisk (S : EndSetup G₀ κ ℓ B e)
    (p : Segment (physical κ w₀) ℓ K) (r : Segment w₁ ℓ K)
    (j : Envelope L ℓ K δ (e*ε/2)) (h : nearWeight ℓ δ (physical κ w₀) w₁)
    (a : Accuracy B d (κ*ℓ) 1 (tolerance n) w₀ l m) :
    Accuracy B d ℓ κ⁻¹ (reserve n) w₁ l m := by
  have k := S.kp
  have i := inv_pos_iff.mpr k
  have b := Field.inv_mul_cancel (show κ≠0 by grind)
  have q : Accuracy B d (κ*ℓ) 1 (tolerance n) (physical κ⁻¹ (physical κ w₀)) l m := by
    rw [Boundary.undo b]
    exact a
  have c := Boundary.stretchAccuracy p.complete i
    (show κ⁻¹*(κ*ℓ)=ℓ by rw [←Semiring.mul_assoc,b,Semiring.one_mul]) q
  rw [Semiring.mul_one] at c
  have u := doubleAccuracy p r G₀.setup.dp S.small (by have :=S.bp;grind) S.base j h
    (le_of_lt i) S.inv c
  have b₀ := mul_le_mul_of_nonneg_right S.top (le_of_lt G₀.ep)
  have h₀ : tolerance (R:=R) n+2*(e*ε/2) ≤ reserve n := by
    apply le_trans _ (pay G₀.ep S.tiny)
    have : e*ε=2*(e*ε/2) := by grind
    grind
  intro t z m f g u₀ i₀ e₀
  exact le_trans (u t z m f g u₀ i₀ e₀) (mul_le_mul_of_nonneg_right h₀ (magNN z))

#print axioms smoothDisk
#print axioms physicalFloor
#print axioms doubleAccuracy
end Optical.Taper.End
