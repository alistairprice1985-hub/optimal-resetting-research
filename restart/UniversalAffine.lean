import UniversalGenerator
import Affine
import Endpoint
open Std Lean.Grind Lean.Grind.OrderedRing Mixture
namespace Universal
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {d : Nat} {B C : R} {p q : R → R}

open Prescription
variable {a : R} {xs ys : List R}

theorem goodSeries (a : R) (ws : List R) : Good (fun z => series a z ws) := by
  induction ws with
  | nil => exact Good.const _
  | cons x xs ih =>
    by_cases h : xs.isEmpty = true
    · simp only [series,h,if_true]; exact Good.const _
    · simp only [series,if_neg h]
      exact (((Good.const 2).sub ((Good.const (2-a)).mul Good.id)).mul
        (Good.const x)).add (Good.id.mul ih)

theorem uniqueSeries (ha : 0 < a) (len : xs.length = ys.length)
    (ev : ∀ z : R, 0 < z → (2-z)*(series a z xs-series a z ys) = 0) :
    xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have ll : xs.length = ys.length := by simpa using len
      have h := (((Good.const 2).sub Good.id).mul
        ((goodSeries a (x::xs)).sub (goodSeries a (y::ys)))).zero ev
      have eq : ys.isEmpty = xs.isEmpty := (sameEmpty (0:R) 0 ll).2
      by_cases e : xs.isEmpty = true
      · rw [series,series,eq,if_pos e,if_pos e] at h
        have iv := Field.inv_mul_cancel (show a ≠ 0 by grind)
        have k := congrArg (fun z => a⁻¹*z) h
        have hxy : x=y := by grind
        simp_all
      · rw [series,series,eq,if_neg e,if_neg e] at h
        have hxy : x=y := by grind
        have rest : xs=ys := by
          apply ih ll
          intro z hz
          have b := ev z hz
          rw [series,series,eq,if_neg e,if_neg e,hxy] at b
          have iv := Field.inv_mul_cancel (show z ≠ 0 by grind)
          have k := congrArg (fun w => z⁻¹*w) b
          grind
        rw [hxy,rest]

/-- The polynomial/list relation retains signed weights too. -/
def Represents (n : Nat) (f : R → R) (ws : List R) : Prop :=
  ws.length = n+1 ∧ ∀ r z : R, (2+r)*z=2 →
    (2+r)^n*((r+rate n)-(1+r)*series (rate n) z ws)=r*(eps n*f r)

theorem Represents.unique (ha : 0 < rate (R:=R) d)
    (hx : Represents d p xs) (hy : Represents d p ys) : xs=ys := by
  apply uniqueSeries ha (hx.1.trans hy.1.symm)
  intro z hz
  let r := 2*z⁻¹-2
  have iv := Field.inv_mul_cancel (show z ≠ 0 by grind)
  have rel : (2+r)*z=2 := by unfold r; grind
  have yr : 0 < 2+r := by
    have := invPos hz
    unfold r; grind
  have pow (n : Nat) : 0 < (2+r)^n := by
    induction n with
    | zero => rw [Semiring.pow_zero]; exact zero_lt_one
    | succ n ih => rw [Semiring.pow_succ]; exact mul_pos ih yr
  have k := Field.inv_mul_cancel (show (2+r)^d ≠ 0 by have := pow d; grind)
  have u := (hx.2 r z rel).trans (hy.2 r z rel).symm
  have b := congrArg (fun v => ((2+r)^d)⁻¹*v) u
  have w : (1+r)*(series (rate d) z xs - series (rate d) z ys)=0 := by grind
  have s : 2-z = z*(1+r) := by grind
  rw [s,Semiring.mul_assoc,w]; grind

theorem Represents.mixLaw (hx : Represents d p xs) (hy : Represents d q ys)
    {u v : R} (hs : u+v=1) :
    Represents d (fun r => u*p r+v*q r) (mix u v xs ys) := by
  have len := hx.1.trans hy.1.symm
  refine ⟨(mixLength u v len).trans hx.1,?_⟩
  intro r z hz
  rw [seriesMix _ _ _ _ len]
  have b := hx.2 r z hz
  have c := hy.2 r z hz
  have k := congrArg (fun y => u*y) b
  have j := congrArg (fun y => v*y) c
  have l := congrArg (fun y => y*(2+r)^d*(r+rate d)) hs
  grind

theorem affineSelector (d : Nat) (hd : 1 ≤ d) :
    ∃ W : (R → R) → List R,
      (∀ p, Norm d 3 p → p (-1)=(-1:R)^d →
        Represents d p (W p) ∧ (∀ w ∈ W p, 0<w) ∧ (W p).sum=1) ∧
      ∀ p q u v, u+v=1 → Norm d 3 p → Norm d 3 q →
        Norm d 3 (fun r => u*p r+v*q r) →
        p (-1)=(-1:R)^d → q (-1)=(-1:R)^d →
        W (fun r => u*p r+v*q r)=mix u v (W p) (W q) := by
  classical
  have existsW (p : R → R) : ∃ ws, Norm d 3 p → p (-1)=(-1:R)^d →
        Represents d p ws ∧ (∀ w ∈ ws, 0<w) ∧ ws.sum=1 := by
    by_cases h : Norm d 3 p ∧ p (-1)=(-1:R)^d
    · obtain ⟨_,_,ws,len,pos,norm,ev⟩ := data hd h.1 h.2
      exact ⟨ws,fun _ _ => ⟨⟨len,ev⟩,pos,norm⟩⟩
    · exact ⟨[],by grind⟩
  let W := fun p => Classical.choose (existsW p)
  have spec (p) := Classical.choose_spec (existsW p)
  refine ⟨W,spec,?_⟩
  intro p q u v h hp hq b l j
  have n : u*p (-1)+v*q (-1)=(-1:R)^d := by
    rw [l,j]
    have := congrArg (fun y => y*(-1:R)^d) h
    grind
  have ha := (data hd b n).2.1
  exact Represents.unique ha (spec _ b n).1 ((spec p hp l).1.mixLaw (spec q hq j).1 h)

#print axioms affineSelector
end Universal
