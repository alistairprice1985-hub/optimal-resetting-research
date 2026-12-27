import SwitchBMPrimitive
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}


noncomputable def area (a b x : R) :=
  trunc (x-0)-trunc (x-a)-trunc (x-b)+trunc (x-(a+b))

theorem truncPos (p : 0≤x) : trunc x=x*x := by
  unfold trunc; rw [if_neg (by grind)]

theorem truncNeg (p : x≤0) : trunc x=0 := by
  unfold trunc; split
  · rfl
  rw [show x=0 by grind]; grind

theorem areaPos (a0 : 0<a) (b0 : 0<b) (l : 0<x) : 0<area a b x := by
  unfold area
  rw [truncPos (by grind)]
  have p := mul_pos a0 b0
  by_cases q : x≤a
  · rw [truncNeg (show x-a≤0 by grind),truncNeg (show x-(a+b)≤0 by grind)]
    by_cases y : x≤b
    · rw [truncNeg (by grind)]; have := mul_pos l l; grind
    rw [truncPos (by grind)]; have := mul_pos b0 (show 0<2*x-b by grind); grind
  rw [truncPos (show 0≤x-a by grind)]
  by_cases k : x≤b
  · rw [truncNeg (by grind),truncNeg (by grind)]
    have := mul_pos a0 (show 0<2*x-a by grind); grind
  rw [truncPos (show 0≤x-b by grind)]
  by_cases m : x≤a+b
  · rw [truncNeg (by grind)]
    have := mul_le_mul_of_nonneg_left (show a+b-x≤a by grind) (show 0≤a+b-x by grind)
    have := mul_le_mul_of_nonneg_left (show a+b-x≤b by grind) (le_of_lt a0)
    grind
  rw [truncPos (by grind)]; grind

noncomputable def layer (E : R → R) (a b x s : R) :=
  cap E 0 x s-cap E a x s-cap E b x s+cap E (a+b) x s

theorem layerNice (e : Exponential E) (a b x : R) : Nice (layer E a b x) :=
  (((capNice e 0 x).sub (capNice e a x)).sub (capNice e b x)).add (capNice e (a+b) x)

theorem layerIdentity (e : Exponential E) (a0 : 0<a) (b0 : 0<b) (s : R) :
    layer E a b 0 s = 2*(1-heat E a s)*(1-heat E b s) := by
  unfold layer
  rw [capLeft (le_refl _),capLeft (le_of_lt a0),capLeft (le_of_lt b0),capLeft (by grind)]
  unfold heat; dsimp only
  rw [show -(0:R)*s=0 by grind,e.zero,show -(a+b)*s= -a*s+ -b*s by grind,e.add]
  grind

theorem layerRight (a0 : 0<a) (b0 : 0<b) (h : a+b<x) :
    layer E a b x=(fun s => 2*a*b*((s*s)*heat E x s)) := by
  funext s; unfold layer
  rw [capRight (by grind),capRight (by grind),capRight (by grind),capRight (by grind)]
  unfold quad; grind

theorem layerOp (e : Exponential E) (h : Good ws) (a b x : R) :
    run ws (layer E a b x)=
      (fun s => run ws (cap E 0 x) s-run ws (cap E a x) s-
      run ws (cap E b x) s+run ws (cap E (a+b) x) s) := by
  have i := capNice e 0 x
  have j := capNice e a x
  have k := capNice e b x
  have l := capNice e (a+b) x
  unfold layer
  rw [h.add ((i.sub j).sub k) l,h.sub (i.sub j) k,h.sub i j]

theorem layerSlope (e : Exponential E) (h : Good ws) (a b s : R) :
    LocalDer (fun x => run ws (layer E a b x) s)
      (fun x => area a b x * (-run ws (atom E x) s)) := by
  simp only [layerOp e h]
  apply ((((capSlope e h 0 s).sub (capSlope e h a s)).sub (capSlope e h b s)).add
    (capSlope e h (a+b) s)).same
  intro x; unfold area; grind

#print axioms layerSlope
end Switch.BM
