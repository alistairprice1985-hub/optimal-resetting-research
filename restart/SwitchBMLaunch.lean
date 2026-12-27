import SwitchBMTrack
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}
open FirstStep
variable {μ ν : List (R × R)}

variable {d ε u₀ v₀ : R}
open Switch.Design
variable {j i : Row R} {L T H δ : R} {js ks : List (Row R)} {X Y : Nat → R}
variable {cs : List R}
variable {B : Board R} {I : Type}
namespace Board
variable {P : (Nat → R) → R}


def mass (B : Board R) (X : Nat → R) (i : Row R) := knob X i*B.d*i.site*i.site
def bulk (B : Board R) (X : Nat → R) := 1+total B.js (B.mass X)
def launch (B : Board R) (X : Nat → R) (s : R) :=
  B.js.map (fun i => (i.site/s,B.mass X i/B.bulk X)) ++ [(1/s,1/B.bulk X)]

theorem massPos (B : Board R) (p : Cube X) (m : i∈B.js) : 0<B.mass X i := by
  have v := B.plan.sound _ m
  exact mul_pos (mul_pos (mul_pos (span v p).1 B.p.dp) v.near) v.near

theorem bulkPos (B : Board R) (p : Cube X) : 0<B.bulk X := by
  have h : ∀ js, (∀ i∈js,i∈B.js) → 0≤total js (B.mass X) := by
    intro js
    induction js with
    | nil => intro _; exact le_refl _
    | cons j js ih =>
      intro m; rw [total]
      have := B.massPos p (m j (by simp))
      have := ih (fun _ h => m _ (by simp [h])); grind
  have := h B.js (fun _ h => h); unfold bulk; grind

theorem mixLaunch (B : Board R) (p : Cube X) (s : R) (f : R → R) :
    mix (B.launch X s) f*B.bulk X =
      f (1/s)+total B.js (fun i => B.mass X i*f (i.site/s)) := by
  have d := B.bulkPos p
  unfold launch
  generalize B.js=js
  induction js with
  | nil =>
    simp only [List.map_nil,List.nil_append,mixCons]
    change (1/B.bulk X*f (1/s)+0)*B.bulk X=f (1/s)+0
    have : 1/B.bulk X*B.bulk X=1 := denom d
    grind
  | cons j js ih =>
    rw [List.map_cons,List.cons_append,mixCons,total]
    have : B.mass X j/B.bulk X*B.bulk X=B.mass X j := denom d
    dsimp only; grind

theorem law (B : Board R) (p : Cube X) (v : 0<s) : Law (B.launch X s) := by
  have d := B.bulkPos p
  have pos (x y : R) (h : 0<x) (l : 0<y) : 0<x/y := by
    apply (mul_lt_mul_iff_of_pos_right l).mp; rw [denom l]; grind
  have mono (x y : R) (h : x<y) : x/s<y/s := by
    apply (mul_lt_mul_iff_of_pos_right v).mp; rw [denom v,denom v]; exact h
  constructor
  · intro i h
    rcases List.mem_append.mp h with g|g
    · obtain ⟨j,u,rfl⟩ := List.mem_map.mp g
      exact ⟨pos _ _ (B.plan.sound _ u).near v,pos _ _ (B.massPos p u) d⟩
    rw [List.mem_singleton.mp g]
    exact ⟨pos _ _ (by grind) v,pos _ _ (by grind) d⟩
  · have z := B.mixLaunch p s (fun _ => 1)
    have j : (fun i => B.mass X i*1)=B.mass X := by funext; grind
    rw [j] at z
    change mix (B.launch X s) (fun _ => 1)*B.bulk X=B.bulk X at z
    have : B.bulk X≠0 := by grind
    grind
  unfold launch
  rw [List.pairwise_append,List.pairwise_map]
  refine ⟨B.plan.ordered.imp ?_,by simp,?_⟩
  · intro i j h; exact mono _ _ h.2.1
  intro i h j g
  obtain ⟨k,u,rfl⟩ := List.mem_map.mp h
  rw [List.mem_singleton.mp g]
  exact mono _ _ (B.plan.sound _ u).far

theorem launchLength (B : Board R) (X : Nat → R) (s : R) :
    (B.launch X s).length=B.js.length+1 := by simp [launch]

#print axioms law
end Board
end Switch.BM
