import SwitchBMMax
import SwitchList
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


theorem finite (hc : CompleteUnit R) (e : Exponential E) (m : Law μ) :
    ∃ cs, cs.length≤μ.length-1 ∧ (∀ c∈cs, 0<c) ∧ Realizes (loss E μ) cs :=
  Switch.finite (capacity hc e m) (fun _ cp => attained hc e m cp)

def WinsAt (E : R → R) (μ : List (R×R)) (c r : R) :=
  ∃ s, 0<s ∧ s*s=r ∧ ∀ x, 0<x → score E μ c x≤score E μ c s

theorem sqrtExists (hc : CompleteUnit R) (r : R) (p : 0<r) : ∃ s, 0<s ∧ s*s=r := by
  obtain ⟨s,h,_,g⟩ := Nice.intermediate hc ((Nice.const r).sub (.mul .id .id))
    (a:=0) (b:=r+1) (by grind) (by have := mul_pos p p; grind) (by grind)
  exact ⟨s,h,by grind⟩

theorem win (e : Exponential E) (m : Law μ) (cp : 0<c) (l : 0<x) :
    WinsAt E μ c (x*x) ↔ Min (loss E μ) c x := by
  constructor
  · rintro ⟨s,h,d,j⟩
    have z : s=x := by
      have t : s+x≠0 := by grind
      have p : (s-x)*(s+x)=0 := by grind
      grind
    subst s
    refine ⟨le_of_lt l,?_⟩
    intro y p
    unfold loss
    by_cases v : y=0
    · rw [v,scoreZero]; have := scorePos e m cp l; grind
    have := j y (by grind); grind
  intro v
  refine ⟨x,l,rfl,?_⟩
  intro y p
  have := v.best y (le_of_lt p)
  unfold loss at this; grind

def RateList (E : R → R) (μ : List (R×R)) (cs : List R) :=
  ∀ c, 0<c → ∃ rs : List R, rs.length=copies c cs+1 ∧ rs.Pairwise (· < ·) ∧
    (∀ r∈rs,0<r) ∧ ∀ r, WinsAt E μ c r ↔ r∈rs

theorem rates {cs : List R} (e : Exponential E) (m : Law μ) (h : Realizes (loss E μ) cs) :
    RateList E μ cs := by
  intro c cp
  obtain ⟨xs,k,o,g⟩ := h c cp
  have t : ∀ x∈xs,0<x := fun _ d => winnerPos e m cp ((g _).mpr d)
  refine ⟨xs.map (fun x => x*x),by simp [k],?_,?_,?_⟩
  · rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ o
    intro a b i j z
    have := mul_pos (show 0<b-a by grind) (show 0<b+a by have := t a i; grind)
    grind
  · intro r l
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp l
    exact mul_pos (t x v) (t x v)
  intro r
  constructor
  · rintro ⟨x,l,rfl,b⟩
    exact List.mem_map.mpr ⟨x,(g x).mp ((win e m cp l).mp ⟨x,l,rfl,b⟩),rfl⟩
  intro j
  obtain ⟨x,v,rfl⟩ := List.mem_map.mp j
  exact (win e m cp (t x v)).mpr ((g x).mpr v)

#print axioms finite
#print axioms rates
end Switch.BM
