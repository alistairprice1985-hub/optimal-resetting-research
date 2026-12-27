import SwitchJet
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}

variable {M : R → R → R}

structure Min (M : R → R → R) (c x : R) : Prop where
  nonneg : 0 ≤ x
  best : ∀ y, 0 ≤ y → M c x ≤ M c y

structure Charge (M : R → R → R) : Prop where
  pos : ∀ x, 0 ≤ x → 0 < M 0 x
  law : ∀ c x, 0 < c → 0 ≤ x → M c x = (1+c*x)*M 0 x

theorem factor (cp : 0<c) (xp : 0≤x) : 0 < 1+c*x := by
  have := mul_nonneg (le_of_lt cp) xp; grind

namespace Charge
variable (h : Charge M)
include h

theorem positive (cp : 0<c) (xp : 0≤x) : 0 < M c x := by
  rw [h.law _ _ cp xp]; exact mul_pos (factor cp xp) (h.pos _ xp)

theorem strict (ep : 0<e) (ec : e<c) (xp : 0≤x) (xy : x<y)
    (w : M e x ≤ M e y) : M c x < M c y := by
  have yp := le_trans xp (le_of_lt xy)
  have cp := lt_trans ep ec
  have u := mul_le_mul_of_nonneg_left w (le_of_lt (factor cp xp))
  rw [h.law _ _ ep xp,h.law _ _ ep yp] at u
  have v := mul_pos (mul_pos (show 0<c-e by grind) (show 0<y-x by grind)) (h.pos y yp)
  apply (mul_lt_mul_iff_of_pos_left (factor ep xp)).mp
  rw [h.law _ _ cp xp,h.law _ _ cp yp]; grind

theorem order (ep : 0<e) (ec : e<c) (u : Min M c x) (v : Min M e y) : x ≤ y := by
  by_cases l : y<x
  · have := h.strict ep ec v.nonneg l (v.best _ u.nonneg)
    have := u.best _ v.nonneg; grind
  grind
end Charge

structure Edge (R : Type) where
  cost : R
  left : R
  right : R

def Before (s t : Edge R) : Prop :=
  t.cost < s.cost ∨ s.cost=t.cost ∧ s.right ≤ t.left

structure Tie (M : R → R → R) (s : Edge R) : Prop where
  cp : 0 < s.cost
  lt : s.left < s.right
  left : Min M s.cost s.left
  right : Min M s.cost s.right

theorem Tie.order {s t : Edge R} (a : Tie M s) (b : Tie M t)
    (h : Charge M) (w : Before s t) : s.right ≤ t.left := by
  rcases w with w|w
  · exact h.order b.cp w a.right b.left
  exact w.2

structure Block (R : Type) where
  cost : R
  rates : List R

def Qualified (M : R → R → R) (b : Block R) :=
  0 < b.cost ∧ b.rates.Pairwise (· < ·) ∧ ∀ x ∈ b.rates, Min M b.cost x

def edges (c : R) : List R → List (Edge R)
| [] => []
| [_] => []
| x::y::zs => ⟨c,x,y⟩::edges c (y::zs)

theorem edgesLength (c : R) (xs : List R) : (edges c xs).length = xs.length-1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      rw [edges,List.length_cons,ih]; simp

theorem edgesSpec (cp : 0<c) (xs : List R) (ord : xs.Pairwise (· < ·))
    (ok : ∀ x ∈ xs, Min M c x) :
    (edges c xs).Pairwise Before ∧
    ∀ t ∈ edges c xs, Tie M t ∧ t.cost=c ∧ t.left ∈ xs := by
  induction xs with
  | nil => simp [edges]
  | cons a xs ih =>
    cases xs with
    | nil => simp [edges]
    | cons b xs =>
      obtain ⟨l,r⟩ := List.pairwise_cons.mp ord
      obtain ⟨u,v⟩ := ih r (fun x h => ok x (by simp [h]))
      rw [edges]
      constructor
      · apply List.pairwise_cons.mpr
        refine ⟨?_,u⟩
        intro t ht
        obtain ⟨_,g,j⟩ := v t ht
        apply Or.inr
        refine ⟨g.symm,?_⟩
        change b ≤ t.left
        rcases List.mem_cons.mp j with z|z
        · rw [z]; exact le_refl _
        exact le_of_lt ((List.pairwise_cons.mp r).1 _ z)
      intro t ht
      rcases List.mem_cons.mp ht with rfl|w
      · exact ⟨⟨cp,l _ (by simp),ok _ (by simp),ok _ (by simp)⟩,rfl,by simp⟩
      obtain ⟨j,k,h⟩ := v _ w
      exact ⟨j,k,List.mem_cons.mpr (.inr h)⟩

def weight (bs : List (Block R)) := (bs.map (fun b => b.rates.length-1)).sum
def flatten (bs : List (Block R)) := bs.flatMap (fun b => edges b.cost b.rates)

theorem flattenSpec (bs : List (Block R)) (ord : bs.Pairwise (fun s t => t.cost < s.cost))
    (ok : ∀ b ∈ bs, Qualified M b) :
    (flatten bs).length = weight bs ∧ (flatten bs).Pairwise Before ∧
    ∀ t ∈ flatten bs, Tie M t ∧ ∃ b ∈ bs, t.cost=b.cost := by
  induction bs with
  | nil => simp [flatten,weight]
  | cons b bs ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp ord
    obtain ⟨l,u,v⟩ := ih q (fun t h => ok _ (by simp [h]))
    obtain ⟨c,d,e⟩ := ok b (by simp)
    obtain ⟨w,z⟩ := edgesSpec c _ d e
    rw [show flatten (b::bs)=edges b.cost b.rates++flatten bs from rfl]
    refine ⟨?_,List.pairwise_append.mpr ⟨w,u,?_⟩,?_⟩
    · rw [List.length_append,edgesLength,l]; simp [weight]
    · intro s hs t ht
      obtain ⟨_,r,a,k⟩ := v _ ht
      exact Or.inl (by rw [k,(z _ hs).2.1]; exact p _ a)
    · intro t ht
      rcases List.mem_append.mp ht with h|h
      · exact ⟨(z _ h).1,b,by simp,(z _ h).2.1⟩
      obtain ⟨j,r,a,k⟩ := v _ h
      exact ⟨j,r,by simp [a],k⟩


#print axioms flattenSpec
end Switch
