import VolExist
import GeoCompare
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {L a b K M : R} {f g F G : R → R}

/-- An increasing function bounding variation of f on each subinterval.
The control may jump at an arbitrary set of points. -/
def Control (L : R) (f F : R → R) := ∀ a b, 0 ≤ a → a ≤ b → b ≤ L →
    -(F b-F a) ≤ f b-f a ∧ f b-f a ≤ F b-F a

def BV (L : R) (f : R → R) := ∃ F, Control L f F

theorem Control.inc (p : Control L f F) (l : 0 ≤ a) (h : a ≤ b) (u : b ≤ L) :
    F a ≤ F b := by have := p a b l h u; grind

theorem Control.bound (p : Control L f F) :
    ∃ K, 0 < K ∧ ∀ x, Inside L x → -K ≤ f x ∧ f x ≤ K := by
  have k := sq_nonneg (a:=f 0)
  have m := sq_nonneg (a:=f 0+1)
  have n := sq_nonneg (a:=f 0-1)
  have t := sq_nonneg (a:=F L-F 0)
  have v := sq_nonneg (a:=F L-F 0-1)
  refine ⟨2+(f 0)^2+(F L-F 0)^2,by grind,?_⟩
  intro x hx
  have := p 0 x (le_refl _) hx.1 hx.2
  have := p.inc hx.1 hx.2 (le_refl _)
  grind

theorem sand {x y : R} (h : -K ≤ x ∧ x ≤ K) (q : -M ≤ y ∧ y ≤ M) :
    -(K*M) ≤ x*y ∧ x*y ≤ K*M := by
  have a := mul_nonneg (show 0 ≤ K-x by grind) (show 0 ≤ M-y by grind)
  have b := mul_nonneg (show 0 ≤ K+x by grind) (show 0 ≤ M+y by grind)
  have c := mul_nonneg (show 0 ≤ K-x by grind) (show 0 ≤ M+y by grind)
  have d := mul_nonneg (show 0 ≤ K+x by grind) (show 0 ≤ M-y by grind)
  grind

theorem BV.mul (p : BV L f) (q : BV L g) : BV L (wt f g) := by
  obtain ⟨F,u⟩ := p
  obtain ⟨G,v⟩ := q
  obtain ⟨K,_,k⟩ := u.bound
  obtain ⟨M,_,m⟩ := v.bound
  refine ⟨fun x => K*G x+M*F x,?_⟩
  intro x y l h t
  have := sand (k x ⟨l,le_trans h t⟩) (v x y l h t)
  have := sand (m y ⟨le_trans l h,t⟩) (u x y l h t)
  unfold wt
  grind

theorem BV.mono (p : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → f a ≤ f b) : BV L f := by
  refine ⟨f,?_⟩
  intro a b l h u
  have := p a b l h u
  grind

theorem powersBV (L : R) (n : Nat) : BV L (mono n) := by
  apply BV.mono
  intro x y l h _
  unfold mono
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact le_refl _
  | succ n ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    exact YLow.product (High.pow_nn l _) l ih h

theorem Control.integral (p : Control L f F) (hc : CompleteUnit R)
    (h : Inside L a) : Integral f a (I f a) := by
  obtain ⟨K,_,z⟩ := p.bound
  have b (x : R) (u : Inside a x) := z x ⟨u.1,le_trans u.2 h.2⟩
  have e : ∃ A, Integral f a A := by
    let v := 0+(a-0)*(-K)
    have l : Lower f a v := Lower.step .start h.1 (fun y u i => (b y ⟨u,i⟩).1)
    have t := l.high (fun y h => (b y h).2)
    obtain ⟨c,u,j⟩ := High.boundedLub hc (fun z => 0 ≤ z ∧ Lower f a (z+v))
      ⟨le_refl _,by rw [show 0+v=v by grind]; exact l⟩
      (show 0 < 1+a*K-v by grind) (by
        rintro z ⟨w,h⟩
        have := h.high (fun y h => (b y h).2)
        exact ⟨w,by grind⟩)
    refine ⟨c+v,?_,?_⟩
    · intro r h
      have := u 0 ⟨le_refl _,by rw [show 0+v=v by grind]; exact l⟩
      by_cases e : v ≤ r
      · have := u (r-v) ⟨by grind,by rw [show r-v+v=r by grind]; exact h⟩
        grind
      grind
    intro r h
    have := j (r-v) (fun y hy => by have := h _ hy.2; grind)
    grind
  
  unfold I
  rw [dif_pos e]
  exact Classical.choose_spec e

theorem Control.local (p : Control L f F) (hc : CompleteUnit R)
    (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ L) :
    -((b-a)*(F b-F a)) ≤ I f b-I f a-(b-a)*f a ∧
    I f b-I f a-(b-a)*f a ≤ (b-a)*(F b-F a) := by
  have h := interval (s:=f a-(F b-F a)) (t:=f a+(F b-F a))
    (p.integral hc ⟨ha,le_trans ab hb⟩) (p.integral hc ⟨le_trans ha ab,hb⟩) ha ab
    (by
      intro x l u
      have := p a x ha l (le_trans u hb)
      have := p.inc (le_trans ha l) u hb
      grind)
  grind

theorem BV.map (p : BV L f) (hc : CompleteUnit R) : BV L (I f) := by
  obtain ⟨F,e⟩ := p
  obtain ⟨K,_,z⟩ := e.bound
  refine ⟨fun x => K*x,?_⟩
  intro a b l h u
  have := interval (e.integral hc ⟨l,le_trans h u⟩)
    (e.integral hc ⟨le_trans l h,u⟩) l h
    (fun x i j => z x ⟨le_trans l i,le_trans j u⟩)
  grind

#print axioms BV.map
#print axioms BV.mul
end Short.Vol
