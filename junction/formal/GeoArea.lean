import GeoCompare
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Geo
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {K L m a b x y u v H : R} {g : R → R}

/-- Reversed cumulative mass on [0,L], e.g. g(t)=∫_{L-t}^L w f.
The assumptions only involve interval masses. -/
structure Mass (g : R → R) (L K m : R) : Prop where
  len : 0 < L
  pos : 0 < K
  total : 0 < m
  zero : g 0=0
  last : g L=m
  inc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → g a ≤ g b ∧ g b-g a ≤ K*(b-a)

/-- A primitive of the squared cumulative mass, characterized by the
Darboux bounds on every subinterval. -/
structure Integral (g : R → R) (L H : R) (F : R → R) : Prop where
  zero : F 0=0
  last : F L=H
  cells : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L →
    (b-a)*(g a)^2 ≤ F b-F a ∧ F b-F a ≤ (b-a)*(g b)^2

variable {F : R → R}

theorem Mass.range (h : Mass g L K m) (lo : 0 ≤ a) (hi : a ≤ L) :
    0 ≤ g a ∧ g a ≤ K*a ∧ g a ≤ m := by
  have := h.zero
  have := h.last
  have := h.inc 0 a (by grind) lo hi
  have := h.inc a L lo hi (by grind)
  grind

theorem Mass.gap (h : Mass g L K m) (lo : 0 ≤ a) (ab : a ≤ b) (hi : b ≤ L) :
    3*K*((b-a)*(g b)^2)-3*K*((b-a)*(g a)^2) ≤ (6*K*K*m)*(b-a)^2 := by
  obtain ⟨u,_,v⟩ := h.range lo (le_trans ab hi)
  obtain ⟨w,_,s⟩ := h.range (le_trans lo ab) hi
  obtain ⟨l,p⟩ := h.inc a b lo ab hi
  have q := YLow.product (show 0 ≤ g b-g a by grind)
    (show 0 ≤ g a+g b by grind) p (show g a+g b ≤ 2*m by grind)
  have hk := h.pos
  have := mul_le_mul_of_nonneg_left q (mul_nonneg (le_of_lt hk) (show 0 ≤ b-a by grind))
  grind

theorem Mass.cost (h : Mass g L K m) : 0 < 6*K*K*m :=
  mul_pos (mul_pos (mul_pos (by grind) h.pos) h.pos) h.total

theorem upper (hc : CompleteUnit R) (h : Mass g L K m) (i : Integral g L H F) :
    3*K*H ≤ 3*K*m^2*L-2*m^3 := by
  have hk := h.pos
  have hl := h.len
  have hm := h.total
  have q := compare (g:=fun t => cap K m t-3*K*F t) hc hl h.cost (by
    intro a b lo ab hi
    have gap := h.gap lo ab hi
    have ar := mul_le_mul_of_nonneg_left (i.cells a b lo ab hi).2 (show 0 ≤ 3*K by grind)
    obtain ⟨x,y,z⟩ := h.range lo (le_trans ab hi)
    have := step (le_of_lt hk) lo ab x y z
    grind)
  have le := (h.range (le_of_lt hl) (le_refl _)).2.1
  rw [h.last] at le
  dsimp only at q
  rw [i.zero,i.last,capFrom (show K*0 ≤ m by grind),capAt le] at q
  grind

theorem lower (hc : CompleteUnit R) (h : Mass g L K m) (i : Integral g L H F) :
    m^3 ≤ 3*K*H := by
  have hk := h.pos
  have q := compare (g:=fun t => 3*K*F t-(g t)^3) hc h.len h.cost (by
    intro a b lo ab hi
    have gap := h.gap lo ab hi
    have ar := mul_le_mul_of_nonneg_left (i.cells a b lo ab hi).1 (show 0 ≤ 3*K by grind)
    obtain ⟨x,y⟩ := h.inc a b lo ab hi
    have := reverseStep (h.range lo (le_trans ab hi)).1 x y
    grind)
  dsimp only at q
  rw [i.zero,i.last,h.zero,h.last] at q
  grind

#print axioms upper
#print axioms lower
end Short.Geo
