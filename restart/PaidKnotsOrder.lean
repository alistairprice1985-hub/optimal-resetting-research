import PaidKnots

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Critical Prescription
namespace PaidKnots
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {M : R → R} {x v : R} {j k : Nat}

/-- Exact order on the rate domain. A nonvanishing numerator and
denominator after removing the power preclude higher-order contact. -/
def Contact (M : R → R) (v x : R) (k : Nat) :=
  ∃ A B : R → R, Expr A ∧ Expr B ∧ A x ≠ 0 ∧ B x ≠ 0 ∧
    ∀ r, 0 ≤ r → (M r-v)*A r=(r-x)^k*B r

theorem goodShift {f : R → R} (e : Expr f) (x : R) : Good (fun d => f (x+d)) := by
  induction e with
  | const => exact Good.const _
  | id => exact (Good.const _).add Good.id
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem powers (a : R) (j k : Nat) : a^(j+k)=a^j*a^k := by
  induction k with
  | zero => rw [Nat.add_zero,Semiring.pow_zero,Semiring.mul_one]
  | succ k ih =>
    rw [show j+(k+1)=j+k+1 by omega,Semiring.pow_succ a (j+k),ih,
      Semiring.pow_succ a k,Semiring.mul_assoc]

theorem Contact.ge (f : Contact M v x j) (g : Contact M v x k)
    (hx : 0 ≤ x) : k ≤ j := by
  obtain ⟨A,B,ea,eb,_,bx,u⟩ := f
  obtain ⟨C,D,ec,ed,cx,_,w⟩ := g
  by_cases h : k ≤ j
  · exact h
  let n := k-j-1
  have e : k=j+(n+1) := by unfold n; omega
  have good := ((goodShift eb x).mul (goodShift ec x)).sub
    (((Good.id.pow (n+1)).mul (goodShift ed x)).mul (goodShift ea x))
  have bad : B (x+0)*C (x+0) - (0:R)^(n+1)*D (x+0)*A (x+0)=0 := by
    apply good.zero
    intro d dp
    have p (m : Nat) : 0 < d^m := by
      induction m with
      | zero => rw [Semiring.pow_zero]; exact zero_lt_one
      | succ m ih => rw [Semiring.pow_succ]; exact mul_pos ih dp
    have pos := p j
    apply Minimal.cancel (show d^j ≠ 0 by grind)
    have f := u (x+d) (by grind)
    have g := w (x+d) (by grind)
    rw [show x+d-x=d by grind] at f g
    rw [e,powers] at g
    have i := congrArg (fun y => y*C (x+d)) f
    have o := congrArg (fun y => y*A (x+d)) g
    grind
  rw [show x+0=x by grind,Semiring.pow_succ] at bad
  grind

theorem Contact.unique (f : Contact M v x j) (g : Contact M v x k)
    (hx : 0 ≤ x) : j=k := by
  have := f.ge g hx
  have := g.ge f hx
  omega

noncomputable def hits (x : R) : List R → Nat := by
  classical
  exact fun xs => (xs.filter (fun y => decide (y=x))).length

theorem strip (ks : List R) (nn : ∀ y ∈ ks, 0 ≤ y) (x : R) :
    ∃ P : R → R, Expr P ∧ P x ≠ 0 ∧
      ∀ r, factors ks r=(r-x)^(hits x ks)*P r := by
  classical
  induction ks with
  | nil =>
    refine ⟨_,Expr.const 1,by grind,?_⟩
    intro r
    simp only [factors,hits,List.filter_nil,List.length_nil,Semiring.pow_zero]
    grind
  | cons y ys ih =>
    have yn := nn y (by simp)
    have ip := inv_pos_iff.mpr (show 0<1+y by grind)
    obtain ⟨P,ep,px,h⟩ := ih (fun z hz => nn z (by simp [hz]))
    by_cases same : y=x
    · subst y
      have l : hits x (x::ys)=hits x ys+1 := by simp [hits]
      refine ⟨_,(Expr.const (1+x)⁻¹).mul ep,by grind,?_⟩
      intro r
      rw [factors,l,Semiring.pow_succ,h]
      grind
    · have l : hits x (y::ys)=hits x ys := by simp [hits,same]
      refine ⟨_,((Expr.id.sub (.const y)).mul (.const (1+y)⁻¹)).mul ep,by grind,?_⟩
      intro r
      rw [factors,l,h]
      grind

/-- Repetition counts coincide with the unique possible rational
order at every nonnegative rate, including zero. -/
theorem multiplicities (N : Nat) (ne : 1 ≤ N) :
    ∃ a : R, 0<a ∧ ∀ ks : List R, ks.length=N → (∀ x ∈ ks, 0 ≤ x) →
      ∃ (h : R) (ws : List R), Witness N a h ws ∧
        ∀ x, 0 ≤ x → ∀ k, Contact (objective N a h ws) (1-h) x k ↔ k=hits x ks := by
  obtain ⟨a,ha,mk⟩ := crossings (R:=R) N ne
  refine ⟨a,ha,?_⟩
  intro ks l nn
  obtain ⟨h,ws,β,A,w,bp,ea,gap⟩ := mk ks l nn
  refine ⟨h,ws,w,?_⟩
  intro x hx k
  obtain ⟨P,ep,px,f⟩ := strip ks nn x
  have contact : Contact (objective N a h ws) (1-h) x (hits x ks) := by
    have ap := (gap x hx).1
    refine ⟨A,_,ea,(Expr.const β).mul ep,by grind,by grind,?_⟩
    intro r hr
    rw [(gap r hr).2.1,f]
    grind
  exact ⟨fun h => Contact.unique h contact hx,fun eq => eq.symm ▸ contact⟩

#print axioms Contact.unique
#print axioms multiplicities
end PaidKnots
