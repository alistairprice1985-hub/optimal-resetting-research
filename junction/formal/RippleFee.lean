import RipplePoly

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

def fee (R : Type) [Field R] (n : Nat) : R := 32^(2*2^n-1:Nat)

theorem feeNext (n : Nat) :
    fee R (n+1)=32*(fee R n*fee R n) := by
  have t : 0<(2:Nat)^n := Nat.pow_pos (by omega)
  have h : 2*2^(n+1)-1=(2*2^n-1)+(2*2^n-1)+1 := by rw [Nat.pow_succ];omega
  unfold fee;rw [h,Semiring.pow_succ,Semiring.pow_add];grind

theorem feeFloor (n : Nat) : (1:R)≤fee R n := by
  induction n with
  | zero => unfold fee;change (1:R)≤32^1;grind
  | succ n ih =>
    rw [feeNext]
    have := YLow.product zero_le_one zero_le_one ih ih
    grind

theorem envelope (e₀ : Exponential E) (n : Nat) :
    Rep (2*2^n) (fee R n) (fun t => cosine n (t-E (-1))) ∧
    Rep (2*2^n) (fee R n) (fun t => wave n (t-E (-1))) := by
  induction n with
  | zero =>
    have o := anchor e₀
    have a : Rep 1 1 (fun t:R => t) := by
      have w := Rep.atom 1 (1:R) 1 (by grind) (by grind)
      simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] using w
    have b := a.sum (Rep.fixed (-E (-1)) 1 (by grind) (by grind))
    have d : Rep 1 2 (fun t => t-E (-1)) := by
      rw [show (fun t => t-E (-1))=(fun t => t+ -E (-1)) by funext;grind]
      exact b.more (by omega) (by grind)
    have v := (Rep.fixed (n:=2) (1:R) 1 (by grind) (by grind)).sum
      (d.square.scale (x:=-2) (b:=2) (by grind) (by grind))
    have z : fee R 0=32 := by unfold fee;change (32:R)^1=32;grind
    rw [z,show (fun t => cosine 0 (t-E (-1)))=(fun t => 1+ -2*(t-E (-1))^2) by
      funext;rw [cosine];grind,show (fun t => wave 0 (t-E (-1)))=(fun _ : R => (1:R)) by funext; rfl]
    exact ⟨v.more (by decide) (by grind),Rep.fixed _ _ (by grind) (by grind)⟩
  | succ n ih =>
    obtain ⟨q,w⟩ := ih
    have h := feeFloor (R:=R) n
    have := YLow.product zero_le_one zero_le_one h h
    have l := (q.square.scale (x:=2) (b:=2) (by grind) (by grind)).sum
      (Rep.fixed (-1) 1 (by grind) (by grind))
    rw [feeNext,show (fun t => cosine (n+1) (t-E (-1)))=(fun t => 2*cosine n (t-E (-1))^2+ -1) by
      funext;rw [cosine];grind,
      show (fun t => wave (n+1) (t-E (-1)))=(fun t => wave n (t-E (-1))*cosine n (t-E (-1))) by funext; rfl]
    exact ⟨l.more (by rw [Nat.pow_succ];omega) (by grind),
      (w.times q).more (by rw [Nat.pow_succ];omega) (by grind)⟩

theorem recipe (e₀ : Exponential E) (n : Nat) :
    Rep (4*2^n) ((32:R)^(4*2^n:Nat)) (fun t => wave n (t-E (-1))^2) := by
  have d := (envelope e₀ n).2.square
  refine d.more (by omega) ?_
  unfold fee; rw [←Semiring.pow_add]
  exact High.pow_mono (by grind) (by omega)

end Ripple

