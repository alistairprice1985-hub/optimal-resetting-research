import SwitchBMChoice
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
variable {V : (Nat → R) → R → R → R}


variable {M : R → R → R} {S D : R → Prop}

def Crossing (M : R → R → R) := ∀ c a x y,0<c → c<a → 0≤x → x<y →
  M c x≤M c y → M a x<M a y

theorem propagate (q : Crossing M) (h : Extend M S D c a b)
    (ce : c≤s) (v : Best M S s x) : Best M D s x := by
  refine ⟨h.sub _ v.1,v.2.1,?_⟩
  intro y ty yp
  by_cases l : S y
  · exact v.2.2 _ l yp
  apply le_trans (v.2.2 _ h.left h.tied.2.1)
  have u := h.tied.2.2 _ ty yp
  by_cases r : c=s
  · rw [←r]; exact u
  exact le_of_lt (q _ _ _ _ h.pos (by grind) h.tied.2.1 (h.first y ty l) u)

theorem toDemand (q : Crossing M) (v : Schedule M cs S) : Demand M cs S := by
  induction v with
  | base => intro c h; simp at h
  | @add c a b S T cs old low h ih =>
    intro d hd
    rw [copies]
    by_cases e : d=c
    · subst d
      rw [if_pos rfl]
      refine ⟨h.pos,?_⟩
      by_cases m : c∈cs
      · obtain ⟨_,rs,l,o,u⟩ := ih _ m
        refine ⟨rs++[b],by simp [l],List.pairwise_append.mpr ⟨o,by simp,?_⟩,?_⟩
        · intro x hx y hy
          rw [List.mem_singleton.mp hy]
          exact h.later x (u x hx).1
        intro x hx
        rcases List.mem_append.mp hx with j|j
        · exact propagate q h (le_refl _) (u x j)
        rw [List.mem_singleton.mp j]
        exact h.new
      have z : copies c cs=0 := by have := mt (present c cs).mpr m; omega
      refine ⟨[a,b],by simp [z],by simp [h.later a h.left],?_⟩
      intro x hx
      simp at hx
      rcases hx with rfl|rfl
      · exact h.tied
      exact h.new
    have m := (List.mem_cons.mp hd).resolve_left e
    rw [if_neg e]
    obtain ⟨dp,rs,l,o,u⟩ := ih _ m
    exact ⟨dp,rs,l,o,fun _ j => propagate q h (low _ m) (u _ j)⟩


theorem outside (B : Board R) (n : ¬B.On B.js x) (l : 0<x) (v : 1≤z) (p : Cube X) :
    B.value z x X≤3*B.ε := by
  have h : x≤B.L ∨ B.T≤x := by
    by_cases r : B.L≤x
    · exact .inr (by by_cases k : B.T≤x; exact k; exact False.elim (n (.inl ⟨r,by grind⟩)))
    exact .inl (by grind)
  have f := B.offstage l (ks:=B.js) (fun _ g => g) B.budget (by
    intro j m
    by_cases h : x≤j.lo
    · exact .inl h
    exact .inr (by by_cases y : j.hi≤x; exact y; exact False.elim (n (.inr ⟨j,m,by grind,by grind⟩))))
  have q : B.baseline x≤B.ε := B.home.small _ l h
  have u := f.1 X p
  have d := B.valueEq l v p
  have r := (B.extraSmall l).1 X p
  have y : 1≤z*(1+B.extra x X) := by
    have := mul_nonneg (show 0≤z by grind) r.1; grind
  have := mul_le_mul_of_nonneg_left y (le_of_lt B.ep)
  apply (mul_le_mul_iff_of_pos_right (show 0<z*(1+B.extra x X) by grind)).mp
  unfold num at d; grind

theorem Game.globalDemand (g : Game B V) (p : Cube X) (h : B.Tied V X)
    (w : (B.js.map Row.cost).Pairwise (· ≤ ·)) (q : Crossing (neg V X))
    (outside : ∀ i∈B.js,∀ x,0≤x → ¬B.On B.js x → V X i.cost x≤3*B.ε) :
    Demand (neg V X) (B.js.map Row.cost) (fun _ => True) := by
  have t : B.Segment B.js := ⟨fun _ h => h,B.plan.ordered,fun _ _ _ h _ => h⟩
  have d := toDemand q (g.schedule p h t w)
  intro c m
  obtain ⟨cp,rs,l,o,k⟩ := d c m
  obtain ⟨i,b,rfl⟩ := List.mem_map.mp m
  obtain ⟨u,j,r,y⟩ := B.home.center
  have up := lt_trans B.home.low j
  obtain ⟨z,v,f⟩ := g.close i b u up (le_trans (le_of_lt r) B.plan.le)
  have a := (B.trackBase up (le_of_lt r)).close v p
  change B.baseline u=1 at y
  refine ⟨cp,rs,l,o,?_⟩
  intro x n
  have r0 := k x n
  refine ⟨trivial,r0.2.1,?_⟩
  intro t _ tp
  by_cases m : B.On B.js t
  · exact r0.2.2 _ m tp
  have d := r0.2.2 u (.inl ⟨le_of_lt j,le_of_lt r⟩) (le_of_lt up)
  have := outside i b t tp m
  have := B.tinyE; have := f X p
  unfold neg at *; grind

#print axioms Game.globalDemand
end Board
end Switch.BM
