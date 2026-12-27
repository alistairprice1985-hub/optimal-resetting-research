import BarrierCapMain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI YLow Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {P S V W X Y : R → Jet R}
open Arbor
def dif (s : R) (f g : R→R) := fun x=>f x-s*g x
def difTree (s : R) (U V : Tree R) : Tree R :=
  ⟨dif s U.trunk V.trunk,dif s U.bridge V.bridge,dif s U.back V.back,dif s U.side V.side⟩

theorem flux {u v h p t ρ : R→R} (hc : CompleteUnit R)
    (l : Poisson L s ρ u v h) (r : Poisson L s ρ v p t)
    (hs : 0<s) (n : Nonneg L (dif s u v)) :
    Edge L (dif s v p) (dif s h t) := by
  refine ⟨l.length,l.position.minus (r.position.scale hc s) hc,
    _,s,l.slope.minus (r.slope.scale hc s) hc,hs,?_⟩
  intro x i a
  have y := l.floor x i
  have z := mul_nonneg (show 0≤ρ x by grind) (n x i)
  have w := mul_nonneg (mul_nonneg (le_of_lt hs) (show 0≤ρ x-1 by grind))
    (show 0≤ -dif s v p x by grind)
  dsimp only [dif] at *
  grind

theorem differences {W : Tree R} {U V : Nat → Tree R} (hc : CompleteUnit R)
    (p : Series c b d e s W U V) (hs : 0<s) (i : Nat) :
    Each c b d e (difTree s (U i) (U (i+1))) := by
  induction i with
  | zero =>
    have r := Field.mul_inv_cancel (show s≠0 by grind)
    have h : BelowMax c b d e (s*s⁻¹) (U 0) := by
      rw [p.seed,r]
      exact ⟨fun _ _=>by change (0:R)≤1-1;grind,fun _ _=>by change (0:R)≤1-1;grind,
        fun _ _=>by change (0:R)≤1-1;grind,fun _ _=>by change (0:R)≤1-1;grind⟩
    have a := (p.eqn 0).major hc hs (le_of_lt (inv_pos_iff.mpr hs)) h
    have g {l : R} {f : R→R} (t : Nonneg l (dist s⁻¹ f)) :
        Nonneg l (dif s (fun _=>1) f) := by
      intro y hy
      have := mul_nonneg (le_of_lt hs) (t y hy)
      unfold dist at this
      unfold dif; grind
    rw [p.seed]
    exact ⟨g a.1,g a.2.1,g a.2.2.1,g a.2.2.2⟩
  | succ i ih =>
    have a := p.eqn i
    have q := p.eqn (i+1)
    change Each c b d e (difTree s (U (i+1)) (U (i+1+1)))
    refine tree hc (V:=difTree s (V (i+1)) (V (i+1+1))) ?_
      (flux hc a.trunk q.trunk hs ih.1) (flux hc a.bridge q.bridge hs ih.2.1)
      (flux hc a.back q.back hs ih.2.2.1) (flux hc a.side q.side hs ih.2.2.2)
    have j : Joined c b (difTree s (U (i+1)) (U (i+1+1))) (difTree s (V (i+1)) (V (i+1+1))) := by
      obtain ⟨⟨_,_⟩,_,_,_⟩ := a.joined
      obtain ⟨⟨_,_⟩,_,_,_⟩ := q.joined
      constructor <;> dsimp only [difTree,dif] <;> grind
    obtain ⟨_,_⟩ := a.reflecting
    obtain ⟨_,_⟩ := q.reflecting
    have := a.target
    have := q.target
    refine ⟨j,?_,fun _=>?_,fun _=>?_⟩ <;> simp only [difTree,dif,a.target,q.target,a.reflecting.1,a.reflecting.2,q.reflecting.1,q.reflecting.2] <;> grind

theorem hitNN {W : Tree R} (hc : CompleteUnit R) (hd : 0≤d)
    (p : Arbor.Family c b d e W) (i : Nat) (hr : 0<r) : 0≤Moments.hit p.moment i r := by
  have t := ((differences hc (p.series _ hr) hr i).2.2.1) 0 ⟨le_refl _,hd⟩
  cases i with
  | zero => rw [(p.series _ hr).seed] at t;exact t
  | succ i => exact t
end BarrierCap
