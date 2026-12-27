import SwitchOrder
import SwitchSlope
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}

variable {M : R → R → R} {p q t : P R} {s : Edge R}

theorem forget (h : Form true n f) : Form false n f := by
  induction h with
  | zero => exact Form.zero
  | step _ _ ih => exact Form.step (by simp) ih

structure Model (M : R → R → R) (d : Nat) (p q t : P R) : Prop where
  charge : Charge M
  hp : Minimal.Series (d+1) p.val
  hq : Form true (d+1) q.val
  link : ∀ x, t.val x=x*q.val x
  newton : Newton (d+1) q t
  pos : ∀ x, 0≤x → 0<p.val x
  raw : ∀ x, 0≤x → M 0 x * p.val x = q.val x

namespace Model
variable (h : Model M d p q t)
include h

theorem ht : Form false (d+2) t.val := by
  have e : t.val = fun x => 0+x*q.val x := by funext x; rw [h.link]; grind
  rw [e]
  exact .step (by simp) (forget h.hq)

theorem qp : ∀ x, 0≤x → 0<q.val x := fun _ l => (h.hq.sign _ l).2 (by omega)
theorem ep (hc : CompleteUnit R) : ∀ x, 0≤x → 0<(t.wr q).val x :=
  fun _ l => Newton.pos hc h.hq h.ht h.newton l

theorem formula (cp : 0<c) (xp : 0≤x) : M c x*p.val x = q.val x+c*t.val x := by
  rw [h.charge.law _ _ cp xp,h.link]
  have := congrArg ((1+c*x)*·) (h.raw _ xp)
  grind

theorem pair (v : Tie M s) : Pair p q t (M s.cost s.left) s.cost s.left s.right := by
  have a := v.left.best _ v.right.nonneg
  have b := v.right.best _ v.left.nonneg
  refine ⟨h.charge.positive v.cp v.left.nonneg,v.cp,v.left.nonneg,v.lt,?_,?_,?_⟩
  · unfold gap; rw [h.formula v.cp v.left.nonneg]; grind
  · unfold gap; rw [le_antisymm a b,h.formula v.cp v.right.nonneg]; grind
  intro x xp
  have u := mul_le_mul_of_nonneg_right (v.left.best x xp) (le_of_lt (h.pos x xp))
  rw [h.formula v.cp xp] at u
  unfold gap; grind

theorem nz (hc : CompleteUnit R) (v : Tie M s) :
    ∃ x, 0≤x ∧ (p.triple q t).val x ≠ 0 := by
  apply (h.pair v).nonzero hc h.qp (h.ep hc)
  obtain ⟨u,x,up,xp,z⟩ := FiniteChain.excess h.hp
    (FiniteChain.productPaid h.hq (by omega) v.cp) (M s.cost s.left)
  have := z x (le_refl _)
  refine ⟨x,by grind,?_⟩
  unfold gap; rw [h.link]; grind

theorem tails (hc : CompleteUnit R) (xs : List (Edge R))
    (ord : xs.Pairwise Before) (ok : ∀ s ∈ xs, Tie M s)
    (ap : 0≤a) (low : ∀ s ∈ xs, a≤s.left ∧ 0<s.left) :
    Zeros (p.triple q t).val (fun y => a<y) (2*xs.length) := by
  induction xs generalizing a with
  | nil => exact .nil _
  | cons s xs ih =>
    obtain ⟨le,ord⟩ := List.pairwise_cons.mp ord
    have v := ok s (by simp)
    obtain ⟨b,l⟩ := low s (by simp)
    have r := lt_trans l v.lt
    have rest := ih ord (fun t ht => ok t (by simp [ht])) (le_of_lt r)
      (by
        intro t ht
        exact ⟨v.order (ok _ (by simp [ht])) h.charge (le _ ht),(low _ (by simp [ht])).2⟩)
    obtain ⟨z,zl,zu,w,u⟩ := (h.pair v).crossings hc h.qp (h.ep hc)
    obtain ⟨y,yl,yu,m⟩ := u l
    rw [List.length_cons,show 2*(xs.length+1)=0+1+(0+1+2*xs.length) by omega]
    exact .next (lt_of_le_of_lt b yl) m (.next yu w (rest.relax (fun _ q => lt_trans zu q)))

theorem edgeBound (hc : CompleteUnit R) (xs : List (Edge R))
    (ord : xs.Pairwise Before) (ok : ∀ s ∈ xs, Tie M s) :
    2*xs.length ≤ d := by
  cases xs with
  | nil => simp
  | cons s xs =>
    obtain ⟨le,ord⟩ := List.pairwise_cons.mp ord
    have v := ok s (by simp)
    have r := lt_of_le_of_lt v.left.nonneg v.lt
    have rest := h.tails hc xs ord (fun t ht => ok t (by simp [ht])) (le_of_lt r)
      (by
        intro t ht
        have w := v.order (ok _ (by simp [ht])) h.charge (le _ ht)
        exact ⟨w,lt_of_lt_of_le r w⟩)
    obtain ⟨z,zl,zu,w,_⟩ := (h.pair v).crossings hc h.qp (h.ep hc)
    have sel : Zeros (p.triple q t).val (Nonneg R) (0+1+2*xs.length) :=
      .next (le_trans v.left.nonneg (le_of_lt zl)) w (rest.relax (fun _ j => lt_trans zu j))
    have := inflections hc (Form.general h.hp) h.hq h.ht h.newton (h.nz hc v) sel
    rw [List.length_cons]; omega

theorem bound (hc : CompleteUnit R) (bs : List (Block R))
    (ord : bs.Pairwise (fun s t => t.cost < s.cost)) (ok : ∀ b ∈ bs, Qualified M b) :
    2*weight bs ≤ d := by
  obtain ⟨l,u,v⟩ := flattenSpec bs ord ok
  rw [←l]; exact h.edgeBound hc _ u (fun _ h => (v _ h).1)

end Model
#print axioms Model.bound
end Switch
