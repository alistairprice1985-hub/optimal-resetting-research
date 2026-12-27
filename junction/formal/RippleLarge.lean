import RippleFit

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

theorem allocate (hn : 65536≤n) :
    ∃ d : Nat,65536*2^d≤n ∧ n+1≤131072*2^d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : 65536≤n
    · obtain ⟨d,l,r⟩ := ih e
      by_cases f : n+2≤131072*2^d
      · exact ⟨d,by omega,f⟩
      exact ⟨d+1,by rw [Nat.pow_succ];omega,by rw [Nat.pow_succ];omega⟩
    · exact ⟨0,by rw [Nat.pow_zero];omega,by rw [Nat.pow_zero];omega⟩

theorem size_needed (p : 0<ε) (v : ε*(2:R)^n≤1) (band : 1≤T*ε^10) :
    (2:R)^(10*n)≤T := by
  have l := pow_le (mul_pos p (power_pos (by grind) _)) v 10
  rw [pow_mul_base,pow_mul_exp,Nat.mul_comm n 10] at l
  have r := power_pos (show (0:R)<2 by grind) (10*n)
  have u := mul_le_mul_of_nonneg_right band (le_of_lt r)
  have tp : 0<T := by
    by_cases h : 0<T
    · exact h
    have := mul_nonneg (show 0≤ -T by grind) (le_of_lt (power_pos p 10))
    grind
  have := mul_le_mul_of_nonneg_left l (le_of_lt tp)
  grind

theorem funding (p : 0<ε) (v : ε*(2:R)^n≤1) (band : 1≤T*ε^10)
    (h : (2:R)^j≤T) (hn : 65536≤n) :
    8*(2:R)^(3*n+8*(j/32+1))≤T := by
  rw [show (8:R)=2^3 by grind,←Semiring.pow_add]
  by_cases l : j≤10*n
  · exact le_trans (High.pow_mono (by grind) (by omega)) (size_needed p v band)
  exact le_trans (High.pow_mono (by grind) (by omega)) h

theorem divideBudget (h : (2:R)^(3*n+8*j)≤B*b^2) :
    (2:R)^(8*j)≤B*b^2*((2:R)^n)⁻¹^3 := by
  have i := inv_pos_iff.mpr (power_pos (show (0:R)<2 by grind) n)
  have s := mul_le_mul_of_nonneg_right h (le_of_lt (power_pos i 3))
  rw [Semiring.pow_add,Nat.mul_comm 3 n,←pow_mul_exp,
    show ((2:R)^n)^3*2^(8*j)*((2:R)^n)⁻¹^3=((2:R)^n*((2:R)^n)⁻¹)^3*2^(8*j) by grind,
    Field.mul_inv_cancel (by have := base (R:=R) n;grind)] at s
  grind

theorem many (hc : CompleteUnit R) (p : 0<ε) (v : ε*(2:R)^n≤1) (band : 1≤K*L^2*ε^10)
    (h : (2:R)^j≤K*L^2) (hn : 65536≤n) (kp : 1≤K) (lo : 0≤L) (hi : L≤1) :
    ∃ M u B b α D m k, 2*b=L ∧ 2*B=K ∧ ε≤α ∧ 1≤k ∧ (j+1)*(n+1)≤8388608*k ∧
      Plan M u B b α D m k := by
  have a := funding p v band h hn
  have o := base (R:=R) (3*n+8*(j/32+1))
  have l : 0<L := by
    by_cases r : L=0
    · rw [r] at a;grind
    grind
  obtain ⟨b,bp,bl⟩ := splitTol l (show (0:R)<2 by grind)
  obtain ⟨B,_,ck⟩ := splitTol (show 0<K by grind) (show (0:R)<2 by grind)
  have big : 2≤B := by
    have := mul_le_mul_of_nonneg_left (pow_le l hi 2) (show 0≤K by grind)
    grind
  rw [←bl,←ck] at a
  have g := divideBudget (n:=n) (j:=j/32+1) (B:=B) (b:=b) (by grind)
  let α := ((2:R)^n)⁻¹
  have ap : 0<α := inv_pos_iff.mpr (power_pos (by grind) _)
  have inv : α*2^n=1 := Field.inv_mul_cancel (by have := base (R:=R) n;grind)
  have af : ε≤α := by
    have := mul_le_mul_of_nonneg_left v (le_of_lt ap)
    have := congrArg (fun z => ε*z) inv
    grind
  obtain ⟨d,t,st⟩ := allocate hn
  have bu := mul_le_mul_of_nonneg_left (High.pow_mono (a:=(2:R)) (by grind) t) (le_of_lt ap)
  obtain ⟨u,D,pl⟩ := fit hc d (j/32+1) bp big ap (by rw [inv] at bu;exact bu) g
  refine ⟨_,_,_,_,_,_,_,_,bl,ck,af,?_,?_,pl⟩
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have r := Nat.mul_le_mul (show j+1≤32*(j/32+1) by omega) st
  have z : 32*(j/32+1)*(131072*2^d)=4194304*(2^d*(j/32+1)) := by grind
  omega

end Ripple
