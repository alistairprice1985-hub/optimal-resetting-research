import SwitchBMSharp
import SwitchBMUnique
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

variable {cs : List R}

open Classical in
noncomputable def sqrtRate (hc : CompleteUnit R) (r : R) :=
  if h : 0<r then Classical.choose (sqrtExists hc r h) else 0

theorem sqrtSpec (hc : CompleteUnit R) (h : 0<r) :
    0<sqrtRate hc r ∧ sqrtRate hc r*sqrtRate hc r=r := by
  rw [sqrtRate,dif_pos h]; exact Classical.choose_spec (sqrtExists hc r h)

theorem sqrtEq (hc : CompleteUnit R) (h : 0<s) : sqrtRate hc (s*s)=s := by
  have t := sqrtSpec hc (mul_pos h h)
  have z : sqrtRate hc (s*s)+s≠0 := by grind
  have u : (sqrtRate hc (s*s)-s)*(sqrtRate hc (s*s)+s)=0 := by grind
  grind

theorem rateEquiv (hc : CompleteUnit R) (e : Exponential E) (m : Law μ) :
    RateList E μ cs ↔ Realizes (loss E μ) cs := by
  refine ⟨?_,rates e m⟩
  intro p c cp
  obtain ⟨rs,k,o,l,v⟩ := p c cp
  refine ⟨rs.map (sqrtRate hc),by simp [k],?_,?_⟩
  · rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ o
    intro a b i j t
    have u := sqrtSpec hc (l a i)
    have w := sqrtSpec hc (l b j)
    by_cases h : sqrtRate hc a<sqrtRate hc b
    · exact h
    have := mul_nonneg (show 0≤sqrtRate hc a-sqrtRate hc b by grind)
      (show 0≤sqrtRate hc a+sqrtRate hc b by grind)
    grind
  intro s
  constructor
  · intro h
    have q := winnerPos e m cp h
    exact List.mem_map.mpr ⟨s*s,(v _).mp ((win e m cp q).mpr h),sqrtEq hc q⟩
  intro h
  obtain ⟨r,t,rfl⟩ := List.mem_map.mp h
  have q := sqrtSpec hc (l _ t)
  apply (win e m cp q.1).mp
  rw [q.2]; exact (v _).mpr t

noncomputable def charged (hc : CompleteUnit R) (E : R → R) (μ : List (R×R)) (c r : R) :=
  (1+r*c)*Mixture.restartMean r (transformF E μ (sqrtRate hc r))

theorem reciprocal (hc : CompleteUnit R) (e : Exponential E) (m : Law μ) (cp : 0<c) (l : 0<x) :
    charged hc E μ c (x*x)*score E μ c x=1 := by
  have q := mul_pos (mul_pos l l) (transformPos e m x)
  have v := scoreEq e m cp l
  have t : x*x*transformF E μ x≠0 := by grind
  have w := Field.inv_mul_cancel t
  unfold charged Mixture.restartMean
  rw [sqrtEq hc l]
  unfold miss scaleF at v
  grind

theorem paidOptimal (hc : CompleteUnit R) (e : Exponential E) (m : Law μ) (cp : 0<c) :
    WinsAt E μ c r ↔ 0<r ∧ ∀ y,0<y → charged hc E μ c r≤charged hc E μ c y := by
  have compare (x y : R) (l : 0<x) (p : 0<y) :
      charged hc E μ c (x*x)≤charged hc E μ c (y*y) ↔ score E μ c y≤score E μ c x := by
    rw [←mul_le_mul_iff_of_pos_right (mul_pos (scorePos e m cp l) (scorePos e m cp p))]
    have a := congrArg (fun z => z*score E μ c y) (reciprocal hc e m cp l)
    have b := congrArg (fun z => z*score E μ c x) (reciprocal hc e m cp p)
    dsimp only at a b
    grind
  constructor
  · rintro ⟨s,p,rfl,h⟩
    refine ⟨mul_pos p p,?_⟩
    intro y k
    obtain ⟨x,a,rfl⟩ := sqrtExists hc y k
    exact (compare _ _ p a).mpr (h x a)
  rintro ⟨p,h⟩
  obtain ⟨s,q,rfl⟩ := sqrtExists hc r p
  exact ⟨s,q,rfl,fun x l => (compare _ _ q l).mp (h _ (mul_pos l l))⟩

theorem exactSize (hc : CompleteUnit R) (e : Exponential E)
    (cs : List R) (p : ∀ c∈cs,0<c) :
    (∀ μ, Law μ → RateList E μ cs → cs.length+1≤μ.length) ∧
    (∃ μ : List (R×R), Law μ ∧ μ.length=cs.length+1 ∧ RateList E μ cs) := by
  obtain ⟨a,μ,m,l,_,r⟩ := sharp hc e cs p
  exact ⟨fun ν n h => a ν n ((rateEquiv hc e n).mp h),μ,m,l,r⟩

#print axioms paidOptimal
#print axioms exactSize
end Switch.BM
