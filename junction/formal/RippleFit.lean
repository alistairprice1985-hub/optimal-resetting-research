import RippleBudget

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

theorem gridBase (hc : CompleteUnit R) (n : Nat) :
    ∃ u:R, Spacing ((2:R)^n) u ∧ u^(2^n:Nat)≤4 := by
  let M : R := 2^n
  have f : 1≤M := base n
  have v := inv_pos_iff.mpr (show 0<M by grind)
  have z := Field.mul_inv_cancel (a:=M) (by grind)
  refine ⟨1+M⁻¹,⟨f,by grind,?_,by change M*(1+M⁻¹-1)=1;grind⟩,?_⟩
  · have := mul_le_mul_of_nonneg_right f (le_of_lt v)
    grind
  obtain ⟨E,e⟩ := Switch.BM.existsExp hc
  apply le_trans (pow_le (by grind) (e.lower M⁻¹) _)
  have t := testPow e (-1) M⁻¹ (2^n)
  unfold test at t
  rw [dyad,show (2:R)^n=M by rfl,z,show -(-1*M⁻¹)=M⁻¹ by grind,
    show -(-1*1:R)=1 by grind] at t
  rw [←t]
  have q := mul_le_mul_of_nonneg_left (anchor e).1 (le_of_lt (e.pos 1))
  have := e.inverse 1
  grind

theorem rangePow (h : 1<u) (y : u^m≤4) (j : Nat) :
    ((u^2)^(m*j))^2 ≤ (2:R)^(8*j) := by
  have t := pow_le (power_pos (by grind) _) y (4*j)
  rw [show (4:R)=2^2 by grind,pow_mul_exp,pow_mul_exp,
    show 2*(4*j)=8*j by omega] at t
  rw [pow_mul_exp,pow_mul_exp,show 2*(m*j*2)=m*(4*j) by grind]
  exact t

theorem fit (hc : CompleteUnit R) (n j : Nat) (bp : 0<b) (h : 2≤B)
    (ap : 0<α) (bu : α*(2:R)^(65536*2^n:Nat)≤1) (fund : (2:R)^(8*j)≤B*b^2*α^3) :
    ∃ u D, Plan ((2:R)^n) u B b α D (n+10) (2^n*j) := by
  obtain ⟨u,sp,y⟩ := gridBase hc n
  obtain ⟨a,pa,aa⟩ := splitTol (mul_pos ap bp) (show (0:R)<2 by grind)
  have up := sp.big
  have vp := power_pos (show 0<u by grind) 2
  let D : Nat → R := fun i => a*((u^2)⁻¹)^i
  have eq : D 0=a := by unfold D;rw [Semiring.pow_zero,Semiring.mul_one]
  have step (i : Nat) : D i=u^2*D (i+1) := by
    unfold D
    rw [Semiring.pow_succ]
    have t := congrArg (fun z => z*(a*((u^2)⁻¹)^i)) (Field.mul_inv_cancel (a:=u^2) (by grind))
    grind
  have scale (i : Nat) : D i*(u^2)^i=a := by
    induction i with
    | zero => rw [eq,Semiring.pow_zero,Semiring.mul_one]
    | succ i ih => rw [step i] at ih;rw [Semiring.pow_succ];grind
  obtain ⟨tiny,extent,err⟩ := budget ap bu
  refine ⟨u,D,⟨sp,?_,fun i => mul_pos pa (power_pos (inv_pos_iff.mpr vp) _),step⟩,
    ap,tiny,err,h,bp,by rw [eq];grind,?_,?_⟩
  · rw [Semiring.pow_add];grind
  · rw [eq]
    have := mul_le_mul_of_nonneg_right extent (le_of_lt bp)
    have := congrArg (fun z => size R (n+10)*z) aa
    grind
  let k : Nat := 2^n*j
  have g : ((u^2)^k)^2 ≤ B*b^2*α^3 := le_trans (rangePow up y j) fund
  have l : B*α*(2*D k)^2*((u^2)^k)^2 = B*α*(2*(D k*(u^2)^k))^2 := by grind
  rw [scale k,aa] at l
  have := power_pos (power_pos vp k) 2
  change 1≤B*α*(2*D k)^2
  by_cases r : 1≤B*α*(2*D k)^2
  · exact r
  have := mul_pos (show 0<1-B*α*(2*D k)^2 by grind) this
  grind

end Ripple
