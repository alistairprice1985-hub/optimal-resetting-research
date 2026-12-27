import RobustTrace
import SwitchBMDiff

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

def cosine : Nat → R → R
  | 0,y => 1-2*y^2
  | n+1,y => 2*cosine n y^2-1

def wave : Nat → R → R
  | 0,_ => 1
  | n+1,y => wave n y*cosine n y

def pulse (E : R → R) (n : Nat) (x : R) :=
  E (-x)*(1-E (-x))*wave n (E (-x)-E (-1))^2

theorem unitWave (n : Nat) (y : R) :
    cosine n y^2+4*y^2*(1-y^2)*((2:R)^n)^2*wave n y^2=1 := by
  induction n with
  | zero => rw [cosine,wave,Semiring.pow_zero];grind
  | succ n ih =>
    have := congrArg (fun a : R => 4*cosine n y^2*a) ih
    rw [cosine,wave,Semiring.pow_succ];grind

theorem waveOne (n : Nat) : cosine n (0:R)=1 ∧ wave n (0:R)=1 := by
  induction n with
  | zero => rw [cosine,wave];grind
  | succ n ih => rw [cosine,wave,ih.1,ih.2];grind

theorem anchor (e₀ : Exponential E) : 1≤4*E (-1) ∧ 2*E (-1)≤1 := by
  obtain ⟨t,_,j⟩ := splitTol (zero_lt_one (R:=R)) (show (0:R)<2 by grind)
  have h := e₀.lower (-t)
  have p := mul_nonneg (show 0≤2*E (-t)-1 by grind) (show 0≤2*E (-t)+1 by grind)
  have u := mul_le_mul_of_nonneg_right (e₀.lower 1) (le_of_lt (e₀.pos (-1)))
  rw [e₀.inverse] at u
  refine ⟨?_,by grind⟩
  rw [show (-1:R)= -t+ -t by grind,e₀.add];grind

theorem hit (e₀ : Exponential E) (n : Nat) : 1≤8*pulse E n 1 := by
  have h := anchor e₀
  have := mul_nonneg (show 0≤E (-1) by have := e₀.pos (-1);grind)
    (show 0≤1-2*E (-1) by grind)
  unfold pulse;rw [show E (-1)-E (-1)=0 by grind,(waveOne n).2];grind

theorem inUnit (e₀ : Exponential E) (hx : 0≤x) : 0<E (-x) ∧ E (-x)≤1 :=
  ⟨e₀.pos _,le_trans (e₀.mono (show -x≤0 by grind)) (by rw [e₀.zero];exact le_refl _)⟩

theorem positive (e₀ : Exponential E) (n : Nat) (hx : 0≤x) : 0≤pulse E n x := by
  have h := inUnit e₀ hx
  exact mul_nonneg (mul_nonneg (le_of_lt h.1) (by grind)) sq_nonneg

theorem waveBudget (n : Nat) (h : -3≤4*y) (l : 4*y≤3) :
    y^2*((2:R)^n)^2*wave n y^2≤1 := by
  have := mul_nonneg (show 0≤3-4*y by grind) (show 0≤3+4*y by grind)
  have := mul_nonneg (show 0≤4*(1-y^2)-1 by grind)
    (mul_nonneg (mul_nonneg (sq_nonneg (a:=y)) (sq_nonneg (a:=(2:R)^n))) (sq_nonneg (a:=wave n y)))
  have := unitWave n y
  have := sq_nonneg (a:=cosine n y)
  grind

theorem kernelBound (e₀ : Exponential E) (hx : 0≤x) (n : Nat) :
    ((2:R)^n)^2*pulse E n x*(x-1)^2≤16*x := by
  obtain ⟨i,j⟩ := inUnit e₀ hx
  have o := anchor e₀
  have a := waveBudget n (y:=E (-x)-E (-1)) (by grind) (by grind)
  suffices l : E (-x)*(1-E (-x))*(x-1)^2≤16*x*(E (-x)-E (-1))^2 by
    have := mul_le_mul_of_nonneg_left a (show 0≤16*x by grind)
    have := mul_le_mul_of_nonneg_right l
      (mul_nonneg (sq_nonneg (a:=(2:R)^n)) (sq_nonneg (a:=wave n (E (-x)-E (-1)))))
    unfold pulse;grind
  by_cases k : x≤1
  · have r := mul_le_mul_of_nonneg_left (e₀.lower (1-x)) (le_of_lt (e₀.pos (-1)))
    rw [←e₀.add,show -1+(1-x)= -x by grind] at r
    have := mul_le_mul_of_nonneg_right o.1 (show 0≤1-x by grind)
    have s : 1-x≤4*(E (-x)-E (-1)) := by grind
    have := mul_le_mul_of_nonneg_left (YLow.product (show 0≤1-x by grind) (show 0≤1-x by grind) s s) hx
    have t := e₀.lower (-x)
    have v := YLow.product (le_of_lt i) (show 0≤1-E (-x) by grind) j (show 1-E (-x)≤x by grind)
    have := mul_le_mul_of_nonneg_right v (sq_nonneg (a:=x-1))
    grind
  have r := mul_le_mul_of_nonneg_left (e₀.lower (x-1)) (le_of_lt i)
  rw [←e₀.add,show -x+(x-1)= -1 by grind] at r
  have := mul_le_mul_of_nonneg_right o.1 (show 0≤x-1 by grind)
  have s : x-1≤4*x*(E (-1)-E (-x)) := by grind
  have := YLow.product (show 0≤x-1 by grind) (show 0≤x-1 by grind) s s
  have c := mul_le_mul_of_nonneg_right (e₀.lower x) (le_of_lt i)
  rw [e₀.inverse] at c
  have w := YLow.product (mul_nonneg hx (le_of_lt i)) (show 0≤1-E (-x) by grind)
    (show x*E (-x)≤1 by grind) (show 1-E (-x)≤1 by grind)
  have := mul_le_mul_of_nonneg_right w (sq_nonneg (a:=x-1))
  apply (mul_le_mul_iff_of_pos_left (show 0<x by grind)).mp
  grind
end Ripple

