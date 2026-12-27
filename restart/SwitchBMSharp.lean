import SwitchBMPlay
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


theorem transfer (B : Board R) (v : 0<s)
    (h : Demand (neg (B.boardScore s) X) cs (fun _ => True)) :
    Demand (loss B.E (B.launch X s)) cs (fun _ => True) := by
  intro c m
  obtain ⟨cp,rs,l,o,p⟩ := h c m
  refine ⟨cp,rs.map (fun x => s*x),by simp [l],?_,?_⟩
  · rw [List.pairwise_map]
    exact o.imp (fun h => mul_lt_mul_of_pos_left h v)
  intro y r
  obtain ⟨x,k,rfl⟩ := List.mem_map.mp r
  have t := p x k
  refine ⟨trivial,mul_nonneg (le_of_lt v) t.2.1,?_⟩
  intro z _ zp
  have d : s*(z/s)=z := by have : z/s*s=z := denom v; grind
  have a : 0≤z/s := by apply (mul_le_mul_iff_of_pos_left v).mp; grind
  have w := t.2.2 (z/s) trivial a
  unfold neg boardScore at w
  rw [d] at w
  unfold loss
  apply (mul_le_mul_iff_of_pos_right (B.normPos v)).mp; grind

theorem realize (hc : CompleteUnit R) (B : Board R)
    (o : (B.js.map Row.cost).Pairwise (· ≤ ·)) :
    ∃ μ : List (R×R), Law μ ∧ μ.length=B.js.length+1 ∧ Realizes (loss B.E μ) (B.js.map Row.cost) := by
  obtain ⟨s,v,g⟩ := B.play hc
  obtain ⟨X,p,h⟩ := g.solve hc
  have d := g.globalDemand p h o (B.crosses v p) (fun _ m _ l => B.outsideBound v p m l)
  have m := B.law p v
  refine ⟨_,m,B.launchLength X s,maximalList ?_ (fun _ cp => attained hc B.p.exp m cp) (B.transfer v d)⟩
  rw [List.length_map,show B.js.length=(B.launch X s).length-1 by rw [B.launchLength]; omega]
  exact capacity hc B.p.exp m
end Board

theorem inverse (hc : CompleteUnit R) (e : Exponential E)
    (cs : List R) (p : ∀ c∈cs,0<c) :
    ∃ μ : List (R×R), Law μ ∧ μ.length=cs.length+1 ∧ Realizes (loss E μ) cs := by
  obtain ⟨ds,k,o⟩ := sortCosts cs
  obtain ⟨a,b,d,u,v,h⟩ := profile hc e
  obtain ⟨ε,L,T,H,js,ep,size,w,n,c,m⟩ := layout h ds (fun _ l => p _ (k.mem_iff.mp l))
  let B : Board R := ⟨E,a,b,d,u,v,ε,L,T,H,js,h,ep,size,w,n,m⟩
  have r : B.js.map Row.cost=ds := c
  obtain ⟨μ,j,g,f⟩ := B.realize hc (by rw [r]; exact o)
  rw [r] at f
  have z := congrArg List.length r
  rw [List.length_map] at z
  refine ⟨μ,j,by rw [g,z,k.length_eq],?_⟩
  intro t l
  rw [←copiesPerm k]
  exact f t l

theorem minimal (hc : CompleteUnit R) (e : Exponential E) (m : Law μ)
    (p : ∀ c∈cs,0<c) (h : Realizes (loss E μ) cs) : cs.length+1≤μ.length := by
  have v : Demand (loss E μ) cs (fun _ => True) := by
    intro c l
    obtain ⟨xs,d,o,k⟩ := h c (p c l)
    refine ⟨p _ l,xs,d,o,?_⟩
    intro x t
    have u := (k _).mpr t
    exact ⟨trivial,u.nonneg,fun y _ => u.best y⟩
  obtain ⟨bs,z,r,_⟩ := pack v
  have := capacity hc e m bs z
  have : 0<μ.length := List.length_pos_iff.mpr m.ne
  omega

theorem sharp (hc : CompleteUnit R) (e : Exponential E)
    (cs : List R) (p : ∀ c∈cs,0<c) :
    (∀ μ, Law μ → Realizes (loss E μ) cs → cs.length+1≤μ.length) ∧
    (∃ μ : List (R×R), Law μ ∧ μ.length=cs.length+1 ∧ Realizes (loss E μ) cs ∧ RateList E μ cs) := by
  obtain ⟨μ,m,l,h⟩ := inverse hc e cs p
  exact ⟨fun _ g => minimal hc e g p,μ,m,l,h,rates e m h⟩

#print axioms sharp
end Switch.BM
