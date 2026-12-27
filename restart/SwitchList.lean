import SwitchCapacity
import SwitchPositive
import SwitchHoltz
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

variable {M : R → R → R} {cs : List R} {bs : List (Block R)}

theorem maximize (u : Capacity M n) :
    ∃ bs, Fits M bs ∧ Capacity M (weight bs) := by
  classical
  induction n with
  | zero =>
    exact ⟨[],by simp [Fits],u⟩
  | succ n ih =>
    by_cases h : ∃ bs, Fits M bs ∧ weight bs=n+1
    · obtain ⟨bs,b,l⟩ := h
      exact ⟨bs,b,by rw [l]; exact u⟩
    apply ih
    intro bs b
    have j := u bs b
    have l : weight bs≠n+1 := fun e => h ⟨bs,b,e⟩
    omega

theorem appendCopies (c : R) (es ds : List R) :
    copies c (es++ds)=copies c es+copies c ds := by
  induction es with
  | nil => simp [copies]
  | cons e es ih =>
    rw [List.cons_append,copies,copies,ih]
    split <;> omega

theorem repCopies (c : R) (n : Nat) : copies c (List.replicate n c)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,copies,ih]

theorem noneCopies (h : c ∉ cs) : copies c cs=0 := by
  have := mt (present c cs).mpr h
  omega

theorem demandList (h : Fits M bs) :
    ∃ cs, cs.length=weight bs ∧ Demand M cs (fun _ => True) ∧
      ∀ c∈cs, ∃ b∈bs, c=b.cost := by
  induction bs with
  | nil => exact ⟨[],rfl,by intro c v; contradiction,by simp⟩
  | cons b bs ih =>
    obtain ⟨o,w⟩ := h
    obtain ⟨lo,u⟩ := List.pairwise_cons.mp o
    obtain ⟨cs,l,d,m⟩ := ih ⟨u,fun _ v => w _ (by simp [v])⟩
    obtain ⟨cp,r,s⟩ := w b (by simp)
    let ds := List.replicate (b.rates.length-1) b.cost
    have sale (c : R) (hc : c ∈ ds) : c=b.cost ∧ 0<b.rates.length-1 := by
      simp [ds] at hc
      grind
    have no : b.cost ∉ cs := by
      intro j
      obtain ⟨a,p,e⟩ := m _ j
      have := lo _ p; grind
    refine ⟨ds++cs,?_,?_,?_⟩
    · simp [ds,l,weight]
    · intro c h
      rw [appendCopies]
      rcases List.mem_append.mp h with v|v
      · obtain ⟨rfl',p⟩ := sale _ v
        subst c
        rw [noneCopies no,show copies b.cost ds=b.rates.length-1 from repCopies _ _]
        exact ⟨cp,b.rates,by omega,r,fun x hx =>
          ⟨trivial,(s _ hx).nonneg,fun y _ hy => (s _ hx).best _ hy⟩⟩
      have z : c ∉ ds := by
        intro j
        have := (sale _ j).1
        exact no (this ▸ v)
      rw [noneCopies z,Nat.zero_add]
      exact d _ v
    intro c v
    rcases List.mem_append.mp v with i|i
    · exact ⟨b,by simp,(sale _ i).1⟩
    obtain ⟨a,j,e⟩ := m _ i
    exact ⟨a,by simp [j],e⟩

theorem finite (u : Capacity M n) (a : ∀ c, 0<c → ∃ x, Min M c x) :
    ∃ cs, cs.length≤n ∧ (∀ c∈cs, 0<c) ∧ Realizes M cs := by
  obtain ⟨bs,h,b⟩ := maximize u
  obtain ⟨cs,l,d,_⟩ := demandList h
  exact ⟨cs,by rw [l]; exact u _ h,fun _ j => (d _ j).1,
    maximalList (by rw [l]; exact b) a d⟩

/-- There is a finite list of costs. At every positive cost, including costs
outside the list, the number of global optimizers is one plus its count. -/
theorem finiteSwitches (hc : CompleteUnit R)
    (hH : ∀ i j, Good (H i j)) (nd : xs.Nodup)
    (hp : ∀ i, Good (p i)) (norm : normalized p xs) (ok : FiniteChain.Physical H xs p t) :
    ∃ cs, cs.length≤(xs.length-1)/2 ∧ (∀ c∈cs, 0<c) ∧ Realizes (FiniteChain.withDelay H xs p t) cs :=
  finite (fun bs b => upper hc hH nd hp norm ok bs b.1 b.2)
    (fun _ cp => attained hc hH nd hp norm ok cp)

#print axioms finiteSwitches
end Switch
