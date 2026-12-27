import ReflectSeed
import ReflectMirror
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}
open Moments Short


theorem below (p : 0<x) (l : x<y) (u : y<z) (i₀ : quart n 1 B C x≤0)
    (j₀ : quart n 1 B C z≤0) : quart n 1 B C y<0 := by
  have t := lt_trans p l;have v := lt_trans t u
  have a := lessSq (le_of_lt p) l;have d := lessSq (le_of_lt t) u
  have q (w : R) (h : 0<w) (e : quart n 1 B C w≤0) : shape B C w≤0 := by
    apply (mul_le_mul_iff_of_pos_left (power_pos h n)).mp
    unfold shape;unfold quart at e;grind
  have j := q x p i₀
  have k := q z v j₀
  have r : shape B C y<0 := by
    have := mul_pos (mul_pos (show 0<y^2-x^2 by grind) (show 0<z^2-y^2 by grind))
      (show 0<z^2-x^2 by grind)
    have := mul_le_mul_of_nonneg_left j (show 0≤z^2-y^2 by grind)
    have := mul_le_mul_of_nonneg_left k (show 0≤y^2-x^2 by grind)
    apply (mul_lt_mul_iff_of_pos_left (show 0<z^2-x^2 by grind)).mp
    unfold shape at *;grind (ematch := 0)
  have r := (mul_lt_mul_iff_of_pos_left (power_pos t n)).mpr r
  unfold shape at r;unfold quart;grind

namespace Seed
variable (d₀ : Seed (2*i) t a B C) (hc : CompleteUnit R)
include d₀ hc

theorem lowOdd (x₀ : 0≤x) (l : x≤t) : 0≤odd (2*i) 1 B C x := by
  have := weak hc (smoothOdd (2*i) 1 B C).basic (le_refl _) x₀
    (fun y i j => d₀.head y (le_of_lt i) (le_trans (le_of_lt j) l))
  rw [initialOdd] at this;exact this

theorem midOdd (u : t≤x) (v : x≤a) : 0≤odd (2*i) 1 B C x := by
  have z := d₀.low
  have h := d₀.lowOdd hc z (le_refl _)
  have y := d₀.same
  by_cases e : x=t ∨ x=a
  · grind
  have p₀ := (smoothOdd (2*i) 1 B C).basic
  by_cases j : odd (2*i) 1 B C x<0
  · obtain ⟨s,i₀,l,r⟩ := locateDown hc p₀ z (by grind : t<x) (by grind)
    obtain ⟨w,k,q,g⟩ := locateUp hc p₀ (by grind : 0≤x) (by grind : x<a) (by grind)
    have right : quart (2*i) 1 B C a≤0 := by
      have := mul_le_mul_of_nonneg_left d₀.endSign (evenPos a i)
      unfold shape at this;unfold quart;grind
    have := below (by grind : 0<s) (lt_trans l k) q r right
    grind
  grind

theorem reflectOdd (w₀ : 0<w) (u : w≤t) :
    odd (2*i) 1 B C (t-w)<odd (2*i) 1 B C (a+w) := by
  by_cases e : t=a
  · have p := d₀.ap
    have h := (smoothOdd (2*i) 1 B C).basic
    have j := weak hc h (by grind : 0≤t-w) (by grind : t-w≤t)
      (fun x l u => d₀.head x (by grind) (by grind))
    exact lt_of_le_of_lt j (h.strict hc d₀.low (by grind) (fun x l _ => d₀.tied e x (by grind)))
  exact (reflection hc d₀.low (by have := d₀.size;grind) d₀.cp d₀.same d₀.anti w₀).2

theorem endOdd (u : a≤x) (v : x≤a+t) : 0≤odd (2*i) 1 B C x := by
  by_cases e : x=a
  · rw [e,d₀.same];exact d₀.lowOdd hc d₀.low (le_refl _)
  have h := d₀.reflectOdd hc (w:=x-a) (by grind) (by grind)
  rw [show a+(x-a)=x by grind] at h
  exact le_of_lt (lt_of_le_of_lt (d₀.lowOdd hc (by grind) (by grind)) h)

theorem far (i₀ : 1≤i) (l : a+t<x) : 0<quart (2*i) 1 B C x := by
  have z := d₀.low
  by_cases m : t=a
  · exact d₀.tied m x (by grind)
  have j : t<a := by have := d₀.size;grind
  have q : 0≤quart (2*i) 1 B C (a+t) := by
    by_cases h : t=0
    · have v := d₀.anti
      rw [h,initialQuart (by omega : 0<2*i)] at v
      rw [show a+t=a by grind];grind
    have v := (reflection hc z j d₀.cp d₀.same d₀.anti (by grind : 0<t)).1
    rw [show t-t=0 by grind,initialQuart (by omega : 0<2*i)] at v
    grind
  obtain ⟨w,p,s,h⟩ := (smoothOdd (2*i) 1 B C).basic.rolle hc z j d₀.same.symm
  by_cases u : quart (2*i) 1 B C x≤0
  · have := below (by grind : 0<w) (by grind : w<a+t) l (by grind) u;grind
  grind

theorem nonnegative (i₀ : 1≤i) (l : 0≤x) : 0≤odd (2*i) 1 B C x := by
  have m := d₀.size;have y := d₀.low
  by_cases p : x≤t
  · exact d₀.lowOdd hc l p
  by_cases j : x≤a
  · exact d₀.midOdd hc (by grind) j
  by_cases q₀ : x≤a+t
  · exact d₀.endOdd hc (by grind) q₀
  have h := (smoothOdd (2*i) 1 B C).basic.strict hc (by grind : 0≤a+t)
    (by grind : a+t<x) (fun _ u _ => d₀.far hc i₀ u)
  exact le_of_lt (lt_of_le_of_lt (d₀.endOdd hc (by grind) (le_refl _)) h)
end Seed
#print axioms Seed.nonnegative
end Reflect
