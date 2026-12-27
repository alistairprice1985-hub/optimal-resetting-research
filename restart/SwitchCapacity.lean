import SwitchBands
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

def Fits (M : R → R → R) (bs : List (Block R)) :=
  bs.Pairwise (fun b d => d.cost<b.cost) ∧ ∀ b∈bs, Qualified M b

theorem insert {s : Block R} (u : Fits M bs) (q : Qualified M s)
    (ne : ∀ t∈bs, t.cost≠s.cost) :
    ∃ ds, Fits M ds ∧ weight ds=s.rates.length-1+weight bs ∧
      ∀ t, t∈ds ↔ t=s ∨ t∈bs := by
  induction bs with
  | nil => exact ⟨[s],⟨by simp,by simpa⟩,by simp [weight],by simp⟩
  | cons b bs ih =>
    obtain ⟨o,w⟩ := u
    obtain ⟨g,v⟩ := List.pairwise_cons.mp o
    by_cases l : b.cost<s.cost
    · refine ⟨s::b::bs,⟨List.pairwise_cons.mpr ⟨?_,o⟩,?_⟩,by simp [weight],by simp⟩
      · intro t h
        rcases List.mem_cons.mp h with rfl|e
        · exact l
        exact lt_trans (g _ e) l
      intro t h; rcases List.mem_cons.mp h with rfl|e
      · exact q
      exact w _ e
    have j : s.cost<b.cost := by have := ne b (by simp); grind
    obtain ⟨ds,⟨ord,good⟩,e,m⟩ := ih ⟨v,fun _ h => w _ (by simp [h])⟩
      (fun _ h => ne _ (by simp [h]))
    refine ⟨b::ds,⟨List.pairwise_cons.mpr ⟨?_,ord⟩,?_⟩,?_,?_⟩
    · intro t ht
      rcases (m _).mp ht with rfl|a
      · exact j
      exact g t a
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|a
      · exact w _ (by simp)
      exact good t a
    · unfold weight at *
      simp only [List.map_cons,List.sum_cons]; omega
    intro t; simp only [List.mem_cons,m]; grind

theorem skipDemand (h : Demand M cs (fun _ => True)) (c : R) :
    Demand M (skipAll c cs) (fun _ => True) := by
  intro e he
  obtain ⟨n,j⟩ := (skipMem c e cs).mp he
  rw [unchanged (Ne.symm n)]
  exact h e j

theorem pack (h : Demand M cs (fun _ => True)) :
    ∃ bs, Fits M bs ∧ weight bs=cs.length ∧ ∀ t∈bs, t.cost∈cs := by
  suffices p : ∀ n, ∀ cs : List R, cs.length ≤ n → Demand M cs (fun _ => True) →
      ∃ bs, Fits M bs ∧ weight bs=cs.length ∧ ∀ t∈bs, t.cost∈cs from
    p cs.length cs (le_refl _) h
  intro n
  induction n with
  | zero =>
    intro es l _
    have : es=[] := by cases es <;> simp_all
    exact ⟨[],by simp [Fits],by simp [weight,this],by simp⟩
  | succ n ih =>
    intro es l u
    by_cases i : es=[]
    · exact ⟨[],by simp [Fits],by simp [weight,i],by simp⟩
    obtain ⟨c,hc⟩ : ∃ c, c∈es := by
      cases es with
      | nil => contradiction
      | cons a es => exact ⟨a,by simp⟩
    have cp := (present c es).mp hc
    have k := partition c es
    obtain ⟨bs,b,w,j⟩ := ih (skipAll c es) (by omega) (skipDemand u c)
    obtain ⟨p,rs,m,o,v⟩ := u c hc
    have z : Qualified M ⟨c,rs⟩ :=
      ⟨p,o,fun r hr => ⟨(v _ hr).2.1,fun y hy => (v _ hr).2.2 y trivial hy⟩⟩
    obtain ⟨ds,d,y,a⟩ := insert b z (fun t ht => ((skipMem c t.cost es).mp (j t ht)).1)
    refine ⟨ds,d,?_,?_⟩
    · change weight ds=rs.length-1+weight bs at y; omega
    intro t ht
    rcases (a _).mp ht with rfl|q
    · exact hc
    exact ((skipMem c t.cost es).mp (j t q)).2

def Capacity (M : R → R → R) (k : Nat) := ∀ bs, Fits M bs → weight bs ≤ k

theorem atMost (h : Demand M cs (fun _ => True)) (u : Capacity M cs.length)
    (rs : List R) (q : Qualified M ⟨c,rs⟩) : rs.length ≤ copies c cs+1 := by
  obtain ⟨bs,b,w,j⟩ := pack (skipDemand h c)
  obtain ⟨ds,d,y,_⟩ := insert b q (fun t ht => ((skipMem c t.cost cs).mp (j t ht)).1)
  have := u ds d
  have := partition c cs
  change weight ds=rs.length-1+weight bs at y
  omega

def Realizes (M : R → R → R) (cs : List R) :=
  ∀ c, 0<c → ∃ rs : List R, rs.length=copies c cs+1 ∧ rs.Pairwise (· < ·) ∧
    ∀ x, Min M c x ↔ x∈rs

theorem maximalList (u : Capacity M cs.length)
    (a : ∀ c, 0<c → ∃ x, Min M c x) (h : Demand M cs (fun _ => True)) :
    Realizes M cs := by
  intro c cp
  obtain ⟨rs,l,o,m⟩ : ∃ rs : List R, rs.length=copies c cs+1 ∧ rs.Pairwise (· < ·) ∧
      ∀ x∈rs, Min M c x := by
    by_cases p : c∈cs
    · obtain ⟨_,rs,l,o,z⟩ := h _ p
      exact ⟨rs,l,o,fun x hx => ⟨(z _ hx).2.1,fun y hy => (z _ hx).2.2 y trivial hy⟩⟩
    have e : copies c cs=0 := by have := mt (present c cs).mpr p; omega
    obtain ⟨x,m⟩ := a c cp
    exact ⟨[x],by simp [e],by simp,by simpa⟩
  refine ⟨rs,l,o,fun x => ⟨?_,m x⟩⟩
  intro f
  by_cases j : x∈rs
  · exact j
  obtain ⟨ys,y,z,w⟩ := SerialGraph.orderedInsert o x j
  have t := atMost h u (c:=c) ys ⟨cp,y,by
    intro r hr
    rcases (w _).mp hr with rfl|r
    · exact f
    exact m _ r⟩
  omega

theorem realize (q : Charge M) (u : Capacity M cs.length)
    (a : ∀ c, 0<c → ∃ x, Min M c x) (v : Schedule M cs (fun _ => True)) :
    Realizes M cs := maximalList u a (v.demand q)

theorem physicalRealizes (hc : CompleteUnit R)
    (hH : ∀ i j, Good (H i j)) (nd : xs.Nodup)
    (hp : ∀ i, Good (p i)) (norm : normalized p xs) (ok : FiniteChain.Physical H xs p t)
    (len : (xs.length-1)/2=cs.length)
    (v : Schedule (FiniteChain.withDelay H xs p t) cs (fun _ => True)) :
    Realizes (FiniteChain.withDelay H xs p t) cs := by
  have := FiniteChain.lengthPositive norm
  obtain ⟨_,_,_,m⟩ := physicalModel matrixNewton hH nd hp norm ok
    (show xs.length=xs.length-1+1 by omega)
  apply realize m.charge _ (fun c cp => attained hc hH nd hp norm ok cp) v
  intro bs b
  rw [←len]
  exact upper hc hH nd hp norm ok bs b.1 b.2
#print axioms physicalRealizes
end Switch
