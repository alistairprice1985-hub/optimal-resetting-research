import RobustScale
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Robust
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}


def Hit (Z : Nat → R) (N : R) (i : Nat) (x : R) :=
  4*Z (i+1)<x ∧ x≤2*N*Z (i+1)

noncomputable def fill (Z : Nat → R) (N : R) (θ : Nat → R) : Nat → R → R
  | 0 => fun _ => 0
  | i+1 => fun x => fill Z N θ i x + θ i *
    (stepAt (4*Z (i+1)) x-stepAt (2*N*Z (i+1)) x)

noncomputable def stack (Z : Nat → R) (N K : R) (k : Nat) (θ : Nat → R) (x : R) :=
  K-(K-K*N⁻¹)*fill Z N θ k x

theorem fillBV (L N : R) (Z θ : Nat → R) (k : Nat) : BV L (fill Z N θ k) := by
  induction k with
  | zero => exact fixed _ _
  | succ j ih => exact plusBV ih (scaleBV _ (subBV (stepBV L _) (stepBV L _)))

theorem stackBV (L N K : R) (Z θ : Nat → R) (k : Nat) : BV L (stack Z N K k θ) :=
  subBV (fixed _ _) (scaleBV _ (fillBV _ _ _ _ _))

namespace Scales
variable (p : Scales k b K q N Z)
include p

theorem span (h : Hit Z N i x) : Z (i+1)<x ∧ x<Z i := by
  have := p.ratio i;have := p.pos (i+1);unfold Hit at h; grind

theorem exclusive (a : Hit Z N i x) (c : Hit Z N j x) : i=j := by
  have := p.span a;have := p.span c
  by_cases l : i<j
  · have := p.down (show i+1≤j by omega); grind
  by_cases m : j<i
  · have := p.down (show j+1≤i by omega); grind
  omega

theorem fillStep (i : Nat) (x : R) (θ : Nat → R) :
    (Hit Z N i x → fill Z N θ (i+1) x=fill Z N θ i x+θ i) ∧
    (¬Hit Z N i x → fill Z N θ (i+1) x=fill Z N θ i x) := by
  have := mul_le_mul_of_nonneg_right p.big (le_of_lt (p.pos (i+1)))
  have := p.pos (i+1)
  rw [fill];unfold Hit stepAt;grind

theorem absent (l : ∀ i, i<n → ¬Hit Z N i x) (θ : Nat → R) : fill Z N θ n x=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [(p.fillStep n x θ).2 (l n (by omega))]
    exact ih (fun i h => l i (by omega))

theorem present (l : i<n) (h : Hit Z N i x) (θ : Nat → R) : fill Z N θ n x=θ i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases a : i=n
    · subst i
      rw [(p.fillStep n x θ).1 h,p.absent (n:=n) (x:=x)
        (fun j u v => by have := p.exclusive h v;omega)];grind
    rw [(p.fillStep n x θ).2 (fun v => a (p.exclusive h v))]
    exact ih (by omega)

theorem range (t₀ : Brouwer.Box k θ) (x : R) : 0≤fill Z N θ k x ∧ fill Z N θ k x≤1 := by
  by_cases l : ∃ i, i<k ∧ Hit Z N i x
  · obtain ⟨i,i₀,h⟩ := l
    rw [p.present i₀ h];exact t₀.2 _ i₀
  rw [p.absent (x:=x) (n:=k) (fun i u v => l ⟨i,u,v⟩)]
  exact ⟨le_refl _,zero_le_one⟩

theorem base : 1≤K*N⁻¹ ∧ K*N⁻¹≤K := by
  have a : K*N⁻¹*N=K := by
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (show N≠0 by have := p.np;grind),Semiring.mul_one]
  have := mul_le_mul_of_nonneg_left p.big (le_of_lt p.kp)
  have := p.floor;have := p.kp
  constructor <;> apply (mul_le_mul_iff_of_pos_right p.np).mp <;> grind

theorem box (t₀ : Brouwer.Box k θ) (x : R) :
    1≤stack Z N K k θ x ∧ stack Z N K k θ x≤K := by
  have h := p.base
  obtain ⟨u,v⟩ := p.range t₀ x
  have := mul_nonneg (show 0≤K-K*N⁻¹ by grind) u
  have := mul_le_mul_of_nonneg_left v (show 0≤K-K*N⁻¹ by grind)
  unfold stack; grind

theorem segment (hc : CompleteUnit R) (l : 0<L) (t₀ : Brouwer.Box k θ) :
    Segment (stack Z N K k θ) L K :=
  ⟨hc,l,⟨ofBV (stackBV _ _ _ _ _ _),fun x _ => (p.box t₀ x).1⟩,fun x _ => (p.box t₀ x).2⟩

theorem lipschitz (v : 0≤δ) (l : Brouwer.Near k δ θ η) (x : R) :
    stack Z N K k θ x-stack Z N K k η x≤K*δ := by
  have a : fill Z N η k x-fill Z N θ k x≤δ := by
    by_cases u : ∃ i, i<k ∧ Hit Z N i x
    · obtain ⟨i,i₀,h⟩ := u
      rw [p.present i₀ h,p.present i₀ h]
      exact (l.symm _ i₀).2
    have j := p.absent (x:=x) (n:=k) (fun i i₀ v => u ⟨i,i₀,v⟩)
    rw [j,j]; grind
  have b₀ := p.base
  have := mul_le_mul_of_nonneg_left a (show 0≤K-K*N⁻¹ by grind)
  have := mul_le_mul_of_nonneg_right b₀.1 v
  unfold stack; grind
end Scales
end Robust
