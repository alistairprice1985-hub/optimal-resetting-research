import VolOp
import GreenResponse
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s t a b m L K : R} {f g u v w : R → R}

theorem compareOn (hc : CompleteUnit R) (d : D f u) (e : D g v)
    (ha : 0 ≤ a) (ab : a ≤ b) (s : ∀ x, a ≤ x → x ≤ b → u x ≤ v x) :
    f b-f a ≤ g b-g a := by
  obtain ⟨F,G,p,k⟩ := d.sub e
  have t := p.decreases hc (show 0 < a+1 by grind)
    (show a+1 ≤ b+1 by grind) (by
      intro y l h
      have j := (k (y-1) (by grind)).2
      rw [show y-1+1=y by grind] at j
      have := s (y-1) (by grind) (by grind)
      grind)
  rw [(k a ha).1,(k b (le_trans ha ab)).1] at t
  grind

theorem rise (hc : CompleteUnit R) (d : D f u) (ha : 0 ≤ a) (ab : a ≤ b)
    (s : ∀ x, a ≤ x → x ≤ b → 0 ≤ u x) : f a ≤ f b := by
  have := compareOn hc (D.const 0) d ha ab s
  grind

theorem delta (hc : CompleteUnit R) (d : D f u) (e : D g v)
    (ha : 0 ≤ a) (ab : a ≤ b) (s : ∀ x, a ≤ x → x ≤ b → u x=v x) :
    f b-f a=g b-g a :=
  le_antisymm (compareOn hc d e ha ab (fun x l h => by rw [s x l h]; exact le_refl _))
    (compareOn hc e d ha ab (fun x l h => by rw [s x l h]; exact le_refl _))

theorem sandwich (hc : CompleteUnit R) (d : D f u) (ha : 0 ≤ a) (ab : a ≤ b)
    (s : ∀ x, a ≤ x → x ≤ b → r ≤ u x ∧ u x ≤ t) :
    (b-a)*r ≤ f b-f a ∧ f b-f a ≤ (b-a)*t := by
  have l := compareOn hc (scaled r D.id) d ha ab
    (fun x h k => show r*1 ≤ u x by have := (s x h k).1; grind)
  have h := compareOn hc d (scaled t D.id) ha ab
    (fun x h k => show u x ≤ t*1 by have := (s x h k).2; grind)
  unfold scale at *
  grind

theorem regularC (c : R) : Regular (fun _ => c) := ⟨_,D.const c⟩
theorem plus (p : Regular f) (q : Regular g) : Regular (fun x => f x+g x) := by
  obtain ⟨u,d⟩ := p
  obtain ⟨v,e⟩ := q
  exact ⟨_,d.add e⟩
theorem minus (p : Regular f) (q : Regular g) : Regular (fun x => f x-g x) := by
  obtain ⟨u,d⟩ := p
  obtain ⟨v,e⟩ := q
  exact ⟨_,d.sub e⟩
theorem prod (p : Regular f) (q : Regular g) : Regular (fun x => f x*g x) := by
  obtain ⟨u,d⟩ := p
  obtain ⟨v,e⟩ := q
  exact ⟨_,d.mul e⟩
theorem prim (hc : CompleteUnit R) (p : Regular f) : Regular (I f) :=
  ⟨_,(ftc hc p).2⟩

/-- Speeds defined on the nonnegative axis with the bounds needed only
on the physical segment. -/
structure Segment (w : R → R) (L K : R) : Prop where
  complete : CompleteUnit R
  len : 0 < L
  speed : Speed L w
  upper : ∀ x, Inside L x → w x ≤ K

theorem Segment.nn (d : Segment w L K) : Nonneg L w :=
  fun x h => le_trans zero_le_one (d.speed.floor x h)

theorem Segment.bound (d : Segment w L K) : 0 < K := by
  have e : Inside L 0 := ⟨le_refl _,le_of_lt d.len⟩
  exact lt_of_lt_of_le zero_lt_one (le_trans (d.speed.floor _ e) (d.upper _ e))

#print axioms sandwich
end Short.Phys
