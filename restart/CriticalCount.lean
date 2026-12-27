import CriticalRolle
import CriticalMultiplicity
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Critical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b : R}

variable {n k : Nat} {P T : R → Prop}

/-- Any finite selection of zeros in increasing order, with positive
    multiplicities. P is the lower cut for the first selected zero. -/
inductive Zeros (f : R → R) : (R → Prop) → Nat → Prop
| nil (P : R → Prop) : Zeros f P 0
| next {P : R → Prop} {x : R} {k n : Nat} (low : P x)
    (m : Mult f x (k+1)) (rest : Zeros f (fun y => x < y) n) :
    Zeros f P (k+1+n)

theorem Zeros.relax (h : Zeros f P n) (cut : ∀ x, P x → T x) : Zeros f T n := by
  cases h with
  | nil => exact Zeros.nil _
  | next low m rest => exact Zeros.next (cut _ low) m rest

theorem prepend (pa : P a) (cut : ∀ x, a < x → P x) (m : Mult f a k)
    (tail : Zeros f (fun x => a < x) n) : Zeros f P (k+n) := by
  cases k with
  | zero => rw [Nat.zero_add]; exact tail.relax cut
  | succ k => exact Zeros.next pa m tail

def Roll (f g : R → R) : Prop :=
  (∀ x y, 0 ≤ x → x < y → f x = 0 → f y = 0 →
    ∃ z, x < z ∧ z < y ∧ Mult g z 1) ∧
  (∀ x k, 0 ≤ x → Mult f x (k+1) → Mult g x k)

theorem gaps (roll : Roll f g) (h : Zeros f P n) (ha : 0 ≤ a) (root : f a = 0)
    (below : ∀ x, P x → a < x) : Zeros g (fun x => a < x) n := by
  induction h generalizing a with
  | nil => exact Zeros.nil _
  | @next P x k n low m rest ih =>
    have ax := below _ low
    have hx : 0 ≤ x := by grind
    obtain ⟨z,az,zx,u⟩ := roll.1 a x ha ax root m.root
    have tail := ih hx m.root (fun _ r => r)
    have endpart := prepend (P:=fun y => z < y) zx (by intros; grind) (roll.2 x k hx m) tail
    rw [show k+1+n=0+1+(k+n) by omega]
    exact Zeros.next az u endpart

abbrev Nonneg (R : Type) [Field R] [LE R] : R → Prop := fun x => 0 ≤ x

theorem reduce (roll : Roll f g) (h : Zeros f (Nonneg R) (n+1)) :
    Zeros g (Nonneg R) n ∧ ∃ x, 0 ≤ x ∧ f x = 0 := by
  generalize e : n+1 = l at h
  cases h with
  | nil => omega
  | @next _ x k j low m rest =>
    have hx : 0 ≤ x := low
    have tail := gaps roll rest hx m.root (fun _ r => r)
    rw [show n=k+j by omega]
    exact ⟨prepend low (fun y h => show 0 ≤ y by grind) (roll.2 x k hx m) tail, x,hx,m.root⟩

/-- U=f/q has derivative c*g/q². -/
theorem descend (hc : CompleteUnit R) {q dq c df : R → R}
    (ef : Expr f) (eg : Expr g) (d : Diff f df) (eq : Expr q) (edq : Expr dq)
    (dd : Diff q dq) (ec : Expr c)
    (pos : ∀ x, 0 ≤ x → 0 < q x) (cp : ∀ x, 0 ≤ x → 0 < c x)
    (link : ∀ x, c x * g x = W f df q dq x) :
    Roll f g ∧ ((∃ x, 0 ≤ x ∧ f x ≠ 0) → (∃ x, 0 ≤ x ∧ f x = 0) →
      ∃ x, 0 ≤ x ∧ g x ≠ 0) := by
  constructor
  · constructor
    · intro x y hx xy fx fy
      obtain ⟨z,a,b,w⟩ := rolle hc xy ef eq d dd (fun t l _ => pos t (by grind)) fx fy
      have h := cp z (by grind)
      rw [←link] at w
      exact ⟨z,a,b,simple eg (Minimal.cancel (by grind) w)⟩
    · intro x k hx m
      exact drop m d eq edq ec (by have := cp x hx; grind) link
  · rintro ⟨x,hx,nz⟩ ⟨y,hy,z⟩
    apply Classical.byContradiction
    intro hn
    have h : ∀ t, 0 ≤ t → W f df q dq t = 0 := by
      intro t ht
      have zg : g t = 0 := by
        by_cases hg : g t = 0
        · exact hg
        exact False.elim (hn ⟨t,ht,hg⟩)
      rw [←link,zg]
      grind
    by_cases a : x < y
    · exact nz (propagate hc a ef eq d dd (fun t l _ => pos t (by grind))
        (.inr z) (fun t l _ => h t (by grind))).1
    · have b : y < x := by grind
      exact nz (propagate hc b ef eq d dd (fun t l _ => pos t (by grind))
        (.inl z) (fun t l _ => h t (by grind))).2
end Critical
