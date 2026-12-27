import FixedEndFit
import OpticMass
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
open Short.Vol Short.RI Correct.Barrier
namespace Optical.Taper.End
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C' D H K L M X Y Z δ α β γ ε κ ℓ T P q Δ : R}
variable {j i n m k N : Nat} {f g F G w₀ w₁ E₀ : R → R} {p l τ : Nat → R}

variable {js : List (Tile R)}

/-- The virtual length enters the optical plan only. The physical arm
    uses the prescribed independent constant terminal speed. -/
noncomputable def retip (B T : R) (js : List (Tile R)) : R → R :=
  glue (width js) (profile B js) (fun _=>T)

theorem retip.core (l : x<width js) : retip B T js x=profile B js x := by
  classical
  unfold retip glue
  rw [if_pos l]

theorem retip.tail (l : width js≤x) : retip B T js x=T := by
  classical
  unfold retip glue
  rw [if_neg (show ¬x<width js by grind)]

theorem extend (p : Fitted B L js w₀)
    (core : ∀ t,0<t → t<width js → w₁ t=w₀ t)
    (tip : ∀ t,width js<t → w₁ t=T) : EndFitted B T Y js w₁ := by
  induction js generalizing w₀ w₁ with
  | nil =>
    rw [EndFitted]
    rw [width] at tip
    exact fun t i _=>tip _ i
  | cons J js ih =>
    rw [Fitted] at p
    rw [EndFitted]
    rw [width] at core tip
    have i := p.1
    have d := p.2.2.length
    refine ⟨i,?_,ih p.2.2 ?_ ?_⟩
    · intro t j k
      rw [core t j (by grind),p.2.1 _ j k]
    · intro t j k
      exact core _ (by grind) (by grind)
    intro t j
    exact tip _ (by grind)

theorem fitting (p : Fitted B L js (profile B js)) (Y T : R) :
    EndFitted B T Y js (retip B T js) :=
  extend p (fun _ _ n=>retip.core n) (fun _ j=>retip.tail (le_of_lt j))

theorem profileFloor (h : Range js a 1) (bp : 1≤B) (yp : 0≤a) (lo : 16≤B*a^2)
    (i : 0≤x) : 4≤profile B js x := by
  induction js generalizing x with
  | nil => rw [profile];grind
  | cons J js ih =>
    classical
    rw [profile]
    unfold glue
    split
    · next j =>
      have b := h J (List.mem_cons.mpr (Or.inl rfl)) x i (le_of_lt j)
      have t := mul_le_mul_of_nonneg_left (powWeak yp b.1 2) (show 0≤B by grind)
      grind
    exact ih (fun j m=>h j (List.mem_cons.mpr (Or.inr m))) (by grind)

theorem retipSegment (p : Segment (profile B js) (X+1) (1024*B))
    (i : width js≤X) (xp : 0<X) (lo : 1≤B) (hi : 1024*B≤T) :
    Segment (retip B T js) X T := by
  have a : Window (width js) T (profile B js) := by
    refine ⟨p.speed.variation.restrict (by grind),?_⟩
    intro t j
    have k : Inside (X+1) t := ⟨j.1,by have := j.2;grind⟩
    exact ⟨p.speed.floor _ k,le_trans (p.upper _ k) hi⟩
  have b : Window (X-width js) T (fun _=>T) := ⟨regularC _,fun _ _=>by grind⟩
  have c := a.cat b
  rw [show width js+(X-width js)=X by grind] at c
  exact ⟨p.complete,xp,⟨c.reg,fun x h=>(c.bound _ h).1⟩,fun x h=>(c.bound _ h).2⟩

theorem retipFloor (h : Range js a 1) (bp : 1≤B) (yp : 0≤a)
    (lo : 16≤B*a^2) (hi : 1024*B≤T) (i : 0≤x) : 4≤retip B T js x := by
  by_cases l : x<width js
  · rw [retip.core l]
    exact profileFloor h bp yp lo i
  rw [retip.tail (show width js≤x by grind)]
  grind

#print axioms fitting
#print axioms retipSegment
#print axioms retipFloor
end Optical.Taper.End
