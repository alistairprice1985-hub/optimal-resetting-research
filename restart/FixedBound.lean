import UniversalCore
import CriticalDerivative
import TransientExpectation
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}

theorem bpos (h : Bound d B f) : 0 ≤ B := by
  cases d with
  | zero => obtain ⟨_,_,_,_⟩ := h; grind
  | succ d => obtain ⟨_,_,_,_,_,_⟩ := h; grind

theorem asExpr (h : Bound d B f) : Expr f := by
  induction d generalizing f with
  | zero =>
    obtain ⟨u,_,_,e⟩ := h
    rw [show f = fun _ => u from funext e]
    exact Expr.const _
  | succ d ih =>
    obtain ⟨u,g,_,_,k,e⟩ := h
    rw [show f = fun x => u+x*g x from funext e]
    exact (Expr.const _).add (Expr.id.mul (ih k))

theorem pad (h : Bound d B f) (l : d ≤ m) : Bound m B f := by
  induction l with
  | refl => exact h
  | step _ ih => exact liftB ih

theorem bmul (h : Bound d B f) (j : Bound m C g) :
    Bound (d+m) (((d:R)+1)*B*C) (fun x => f x*g x) := by
  induction d generalizing f with
  | zero =>
    obtain ⟨u,l,r,e⟩ := h
    simp only [e,Semiring.natCast_zero,Nat.zero_add]
    exact mono (Universal.times j l r) (by grind)
  | succ d ih =>
    obtain ⟨u,v,l,r,k,e⟩ := h
    have t := ih k
    have eq : (fun x => f x*g x) = (fun x => u*g x+x*(v x*g x)) := by
      funext x; rw [e]; grind
    rw [eq,Nat.succ_add,Semiring.natCast_succ]
    exact mono (plus (pad (Universal.times j l r) (by omega)) (shift (bpos t) t)) (by grind)

theorem atUnit (h : Bound d B f) (l : -1 ≤ x) (r : x ≤ 1) :
    -(((d:R)+1)*B) ≤ f x ∧ f x ≤ ((d:R)+1)*B := by
  induction d generalizing f with
  | zero =>
    obtain ⟨_,_,_,e⟩ := h
    rw [e,Semiring.natCast_zero]; grind
  | succ d ih =>
    obtain ⟨_,_,_,_,k,e⟩ := h
    have t := ih k
    have := Universal.interval l r t.1 t.2
    rw [e,Semiring.natCast_succ]; grind

theorem natpos (d : Nat) : 0 ≤ (d:R) := by
  induction d with
  | zero => rw [Semiring.natCast_zero]; exact le_refl _
  | succ d ih => rw [Semiring.natCast_succ]; grind

/- Weighted Euler operator c f + x f'. -/
open Classical in
noncomputable def E (c : R) (f : R → R) (x : R) :=
  if h : ∃ g, Diff f g then c*f x+x*(Classical.choose h) x else 0
theorem eqE (h : Diff f g) (c x : R) : E c f x = c*f x+x*g x := by
  have t : ∃ g, Diff f g := ⟨_,h⟩
  rw [E,dif_pos t,(Classical.choose_spec t).unique h x]

theorem addE (u : Expr f) (v : Expr g) (c x : R) :
    E c (fun t => f t+g t) x = E c f x + E c g x := by
  obtain ⟨_,_,e⟩ := u.diff
  obtain ⟨_,_,z⟩ := v.diff
  rw [eqE (e.add z),eqE e,eqE z]
  grind

theorem stepE (h : Expr f) (c a x : R) :
    E c (fun t => a+t*f t) x = c*a+x*E (c+1) f x := by
  obtain ⟨_,_,u⟩ := h.diff
  rw [eqE ((Diff.const a).add (Diff.id.mul u)),eqE u]
  grind

theorem eBound (h : Bound d B f) (ha : 1 ≤ a) :
    Bound d ((a+d)*B) (E a f) := by
  induction d generalizing f a with
  | zero =>
    obtain ⟨u,l,r,e⟩ := h
    rw [show f = (fun _ => u) from funext e,Semiring.natCast_zero]
    have t := Universal.interval (show -a ≤ a by grind) (le_refl a) l r
    exact ⟨a*u,by grind,by grind,fun x => by rw [eqE (Diff.const u)]; grind⟩
  | succ d ih =>
    obtain ⟨u,g,l,r,k,e⟩ := h
    rw [show f = (fun t => u+t*g t) from funext e,Semiring.natCast_succ]
    have t := Universal.interval (show -a ≤ a by grind) (le_refl a) l r
    have := mul_nonneg (natpos (R:=R) d) (bpos k)
    have := bpos k
    exact ⟨a*u,E (a+1) g,by grind,by grind,mono (ih k (by grind)) (by grind),stepE (asExpr k) _ _⟩

theorem solveE (h : Bound d B f) (ha : 1 ≤ a) :
    ∃ g, Bound d B g ∧ ∀ x, E a g x = f x := by
  have ap : 0 < a := by grind
  have div (u : R) (l : -B ≤ u) (r : u ≤ B) : -B ≤ u/a ∧ u/a ≤ B ∧ a*(u/a)=u := by
    have b := bpos h
    have z := mul_le_mul_of_nonneg_right ha b
    have t := denom (x:=u) ap
    exact ⟨(mul_le_mul_iff_of_pos_right ap).mp (by grind),(mul_le_mul_iff_of_pos_right ap).mp (by grind),by grind⟩
  clear ap
  induction d generalizing f a with
  | zero =>
    obtain ⟨u,l,r,e⟩ := h
    obtain ⟨v,w,j⟩ := div u l r
    exact ⟨_,Universal.constant 0 v w,fun x => by rw [eqE (Diff.const _),e]; grind⟩
  | succ d ih =>
    obtain ⟨u,g,l,r,k,e⟩ := h
    obtain ⟨v,w,j⟩ := div u l r
    obtain ⟨q,z,t⟩ := ih k (a:=a+1) (by grind) (by
      intro u l r
      have ap : 0 < a+1 := by grind
      have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ a+1 by grind) (bpos k)
      have t := denom (x:=u) ap
      exact ⟨(mul_le_mul_iff_of_pos_right ap).mp (by grind),(mul_le_mul_iff_of_pos_right ap).mp (by grind),by grind⟩)
    refine ⟨fun x => u/a+x*q x,⟨_,_,v,w,z,fun _ => rfl⟩,?_⟩
    intro x
    rw [stepE (asExpr z),j,t,e]

end Fixed
