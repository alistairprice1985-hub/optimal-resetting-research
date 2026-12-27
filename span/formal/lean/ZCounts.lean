import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped ContDiff
open Finset Real
namespace ResetSpanCheck

/-!
A confluent zero count and constant-coefficient Rolle reduction.
The natural number in Cluster counts zeros after the first one.
-/
abbrev Smooth (f : ℝ → ℝ) := ContDiff ℝ ∞ f

def Van (f : ℝ → ℝ) (x : ℝ) (n : ℕ) := ∀ j ≤ n, iteratedDeriv j f x = 0

inductive Cluster (f : ℝ → ℝ) : ℝ → ℝ → ℕ → Prop
  | pt {x : ℝ} {n : ℕ} (e : Van f x n) : Cluster f x x n
  | join {a b c d : ℝ} {k l : ℕ} (L : Cluster f a b k)
      (gap : b < c) (R : Cluster f c d l) : Cluster f a d (k+l+1)

variable {f g : ℝ → ℝ} {a b c x : ℝ} {n : ℕ}

theorem SmN (hf : Smooth f) (k : ℕ) (t : ℝ) : ContDiffAt ℝ k f t :=
  hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

theorem Van.base (h : Van f x n) : f x = 0 := by
  simpa using h 0 (Nat.zero_le _)

theorem Van.sub (u : Van f x n) (v : Van g x n) (hf : Smooth f) (hg : Smooth g) :
    Van (f-g) x n := by
  intro j hj
  rw [iteratedDeriv_sub (SmN hf j x) (SmN hg j x), u j hj,v j hj,sub_zero]

theorem Van.mul (u : Van f x n) (hf : Smooth f) (hg : Smooth g) :
    Van (g*f) x n := by
  intro j hj
  rw [iteratedDeriv_mul (SmN hg j x) (SmN hf j x)]
  refine sum_eq_zero ?_
  intro i hi
  rw [u (j-i) (by omega),mul_zero]

theorem Cluster.endpoints (w : Cluster f a b n) :
    f a = 0 ∧ f b = 0 ∧ a ≤ b := by
  induction w with
  | pt e => exact ⟨e.base,e.base,le_rfl⟩
  | join L h R l r => exact ⟨l.1,r.2.1,(l.2.2.trans h.le).trans r.2.2⟩

def shift (c : ℝ) (f : ℝ → ℝ) := deriv f + fun x => c * f x

theorem smooth_shift (hf : Smooth f) (c : ℝ) : Smooth (shift c f) :=
  (contDiff_infty_iff_deriv.mp hf).2.add (contDiff_const.mul hf)

theorem Van.shifted (hf : Smooth f) (e : Van f x (n+1)) (c : ℝ) :
    Van (shift c f) x n := by
  intro j hj
  have d : Smooth (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have l : Smooth (fun t => c * f t) := contDiff_const.mul hf
  unfold shift
  rw [iteratedDeriv_add (SmN d j x) (SmN l j x), ← iteratedDeriv_succ',
    iteratedDeriv_const_mul_field, e _ (by omega),e j (by omega),mul_zero,add_zero]


theorem cross (hf : Smooth f) (e : f a = 0) (w : f b = 0) (h : a < b) (c : ℝ) :
    ∃ x, a < x ∧ x < b ∧ Cluster (shift c f) x x 0 := by
  let p (t : ℝ) := Real.exp (c*t) * f t
  have dp (t : ℝ) : HasDerivAt p (Real.exp (c*t) * shift c f t) t := by
    have d := (contDiff_infty_iff_deriv.mp hf).1 t
    have b₁ := ((hasDerivAt_id' t).const_mul c).exp
    convert b₁.fun_mul d.hasDerivAt using 1
    simp only [shift, Pi.add_apply]
    ring
  obtain ⟨t,h₁,h₂⟩ := exists_hasDerivAt_eq_zero (f := p)
    (f' := fun t => Real.exp (c*t) * shift c f t) h
    (fun t _ => (dp t).continuousAt.continuousWithinAt)
    (by simp [p,e,w]) (fun t _ => dp t)
  have q := (mul_eq_zero.mp h₂).resolve_left (Real.exp_ne_zero _)
  refine ⟨t,h₁.1,h₁.2, .pt ?_⟩
  intro j hj
  have : j = 0 := by omega
  simpa [this] using q


theorem Cluster.peel (w : Cluster f a b n) (hf : Smooth f) (s : ℝ) :
    n = 0 ∨ ∃ i j k, a ≤ i ∧ j ≤ b ∧ n = k+1 ∧ Cluster (shift s f) i j k := by
  induction w with
  | @pt x n h =>
    cases n with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr ⟨x,x,k,le_rfl,le_rfl,rfl,.pt (h.shifted hf s)⟩
  | @join a b c d k l L h R u v =>
    obtain ⟨z,bz,zc,M⟩ := cross hf L.endpoints.2.1 R.endpoints.1 h s
    have az := L.endpoints.2.2.trans bz.le
    have zd := zc.le.trans R.endpoints.2.2
    right
    rcases u with rfl|⟨i,j,r,ai,jb,rfl,U⟩ <;>
      rcases v with rfl|⟨p,q,t,cp,qd,rfl,V⟩
    · exact ⟨z,z,0,az,zd,rfl,M⟩
    · exact ⟨z,q,0+t+1,az,qd,by omega,.join M (zc.trans_le cp) V⟩
    · exact ⟨i,z,r+0+1,ai,zd,by omega,.join U (jb.trans_lt bz) M⟩
    · exact ⟨i,q,(r+0+1)+t+1,ai,qd,by omega,
        .join (.join U (jb.trans_lt bz) M) (zc.trans_le cp) V⟩

def kill : List ℝ → (ℝ → ℝ) → (ℝ → ℝ)
  | [], f => f
  | s::ss, f => kill ss (shift s f)

theorem Cluster.roots (w : Cluster f a b n) (hf : Smooth f) (d : List ℝ)
    (enough : d.length ≤ n) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ kill d f t = 0 := by
  induction d generalizing f a b n with
  | nil => exact ⟨a,le_rfl,w.endpoints.2.2,w.endpoints.1⟩
  | cons s d ih =>
    rw [List.length_cons] at enough
    rcases w.peel hf s with h|⟨i,j,k,ai,jb,nk,h⟩
    · omega
    obtain ⟨t,it,tj,r⟩ := ih h (smooth_shift hf s) (by omega)
    exact ⟨t,ai.trans it,tj.trans jb,r⟩

end ResetSpanCheck

