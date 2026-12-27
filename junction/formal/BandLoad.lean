import BandString
import BandChange
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Vol
variable {l : Law T R (fun _ => True)} {Y r L m y x : R}
variable {J : (R → R) → R} {f g : R → R} {F : R → T → R}

/-- Physical reflecting response via the min-kernel equation in physical space.
f is extended to [0,1] for convenience, with the same equation there. -/
def Load (J : (R → R) → R) (r x : R) :=
  ∃ f : R → R, BV 1 f ∧ J f=x ∧
    ∀ u, Coexist.Inside 1 u → f u+r*J (fun t => low u t*f t)=1

def Represents (l : Law T R (fun _ => True)) (X : T → R) (m : R)
    (J : (R → R) → R) :=
  ∀ f, BV 1 f → l.ok (fun t => f (X t)) ∧ J f=m*l.I (fun t => f (X t))

theorem weighted (p : BV 1 f) (x : R) : BV 1 (fun t => low x t*f t) :=
  (show BV 1 (fun t => low x t) from BV.mono
    (fun _ _ _ h _ => lowInc (le_refl _) h)).mul p

theorem extend (p : Space l X) (v : Represents l X m J) (hm : 0 < m) (hr : 0 ≤ r)
    {u : T → R} (o : l.ok u) (b : ∀ t, Coexist.Inside 1 (u t))
    (eq : ∀ t, u t+r*(m*applyK l X low u t)=1) :
    Load J r (m*l.I u) := by
  let f := fun x => 1-r*(m*l.I (fun s => low x (X s)*u s))
  have e : (fun t => f (X t))=u := by
    funext t
    have h := eq t
    unfold applyK at h
    unfold f
    grind
  have d : BV 1 f := by
    refine ⟨fun x => -f x,?_⟩
    intro x y _ h _
    have t := l.mono _ _ (l.mul _ _ (p.kernel x) o) (l.mul _ _ (p.kernel y) o)
      (fun i _ => mul_le_mul_of_nonneg_right (lowInc h (le_refl _)) (b i).1)
    have := mul_le_mul_of_nonneg_left t (mul_nonneg hr (le_of_lt hm))
    unfold f
    grind
  refine ⟨f,d,(v f d).2.trans (by rw [e]),?_⟩
  intro x _
  rw [(v _ (weighted d x)).2,show (fun t => low x (X t)*f (X t))=(fun t => low x (X t)*u t) by funext t; rw [show f (X t)=u t from congrFun e t]]
  unfold f
  grind

theorem same (hc : CompleteUnit R) (p : Space l X)
    {a b : T → R} (i : l.ok a) (j : l.ok b)
    (ha : ∀ t, a t+r*(m*applyK l X low a t)=1)
    (hb : ∀ t, b t+r*(m*applyK l X low b t)=1) : l.I a=l.I b := by
  have step {u v : T → R} (o : l.ok u) (d : l.ok v)
      (q : ∀ t, v t+r*(m*applyK l X low v t)=1) :
      l.I u=pair l u v+(r*m)*pair l u (applyK l X low v) := by
    have k : l.ok (fun i => u i*applyK l X low v i) := l.mul _ _ o (p.image d)
    have e := l.sum _ _ (l.mul _ _ o d) (l.mul _ _ (l.constant (r*m)) k)
    rw [l.factor _ _ k] at e
    have id : (fun t => u t*v t+r*m*(u t*applyK l X low v t))=u := by
      funext t
      have := congrArg (fun y => u t*y) (q t)
      dsimp only at this
      grind
    rw [id] at e
    exact e
  have sym : pair l a b=pair l b a := by
    unfold pair
    rw [show (fun t => a t*b t)=(fun t => b t*a t) by funext t; grind]
  rw [step i j hb,step j i ha,sym,le_antisymm (p.le hc i j) (p.le hc j i)]

theorem loadIff (hc : CompleteUnit R) (hm : 0 < m) (p : Plan l F Y)
    (i : Coexist.Inside Y y) (hr : 0 ≤ r) (v : Represents l (F y) m J) :
    let s := p.data hc hm
    Load J r x ↔ x=m*l.I (s.val (s.f y r)) := by
  let s := p.data hc hm
  let u := s.val (s.f y r)
  have e : ∀ t, u t+r*(m*applyK l (F y) low u t)=1 := s.equation y r i hr
  have o : l.ok u := s.ok _
  constructor
  · rintro ⟨f,h,z,a⟩
    rw [←z,(v f h).2]
    refine congrArg (fun x => m*x) (same hc (p.space y) (v _ h).1 o ?_ e)
    intro t
    have g := a _ ((p.space y).unit t)
    rw [(v _ (weighted h _)).2] at g
    exact g
  intro q
  rw [q]
  exact extend (p.space y) v hm hr o (s.small y r i hr) e

#print axioms loadIff
end Band
