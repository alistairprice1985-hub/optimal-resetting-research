import MixJet
import VolOp
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {f g F : R → R} {L x y m M : R}

def Box (L M : R) (f : R → R) := ∀ x, Inside L x → 0 ≤ f x ∧ f x ≤ M

theorem lowerable (hc : CompleteUnit R) (b : Box x M f) (hx : 0 ≤ x) :
    Integral f x (I f x) := by
  have s : Lower f x 0 := by
    have t := Lower.step (t:=0) Lower.start hx (fun y p q => (b y ⟨p,q⟩).1)
    rw [show (0:R)+(x-0)*0=0 by grind] at t
    exact t
  have u := s.high (fun y hy => (b y hy).2)
  obtain ⟨a,h,z⟩ := High.boundedLub hc (fun v => 0 ≤ v ∧ Lower f x v)
    ⟨le_refl _,s⟩ (show 0 < 1+x*M by grind) (by
      rintro v ⟨p,k⟩
      have := k.high (fun y hy => (b y hy).2)
      exact ⟨p,by grind⟩)
  have e : ∃ A, Integral f x A := by
    refine ⟨a,?_,fun t ht => z t (fun _ c => ht _ c.2)⟩
    intro v l
    by_cases p : 0 ≤ v
    · exact h _ ⟨p,l⟩
    have := h 0 ⟨le_refl _,s⟩
    grind
  unfold I
  rw [dif_pos e]; exact Classical.choose_spec e

theorem Box.restrict (b : Box L M f) (h : x ≤ L) : Box x M f :=
  fun _ k => b _ ⟨k.1,le_trans k.2 h⟩

theorem Box.integral (b : Box L M f) (hc : CompleteUnit R) (hx : Inside L x) :
    Integral f x (I f x) := lowerable hc (b.restrict hx.2) hx.1

theorem Box.map (b : Box L M f) (hc : CompleteUnit R) : Box L (L*M) (I f) := by
  intro x hx
  have j := (b.integral hc ⟨le_refl 0,le_trans hx.1 hx.2⟩).zero
  have t := interval (b.integral hc ⟨le_refl 0,le_trans hx.1 hx.2⟩)
    (b.integral hc hx) (le_refl _) hx.1 (fun y l u => b _ ⟨l,le_trans u hx.2⟩)
  have n := b x hx
  have := mul_le_mul_of_nonneg_right hx.2 (le_trans n.1 n.2)
  grind

theorem Lower.lift (p : Lower f x y) (h : Below x f g) : Lower g x y := by
  induction p with
  | start => exact .start
  | step q b l ih =>
    exact Lower.step (ih (fun y k => h _ ⟨k.1,le_trans k.2 b⟩)) b
      (fun y i j => le_trans (l _ i j) (h _ ⟨le_trans q.nn i,j⟩))

theorem integralMono (hc : CompleteUnit R) (a : Box L m f) (b : Box L M g)
    (h : Below L f g) : Below L (I f) (I g) := by
  intro x hx
  exact (a.integral hc hx).2 _ (fun _ p =>
    (b.integral hc hx).1 _ (p.lift (fun y i => h _ ⟨i.1,le_trans i.2 hx.2⟩)))

def GlobalBox (M : R) (g : R → R) := ∀ x, 0 ≤ x → 0 ≤ g x ∧ g x ≤ M

theorem GlobalBox.bounds (p : GlobalBox M g) (hc : CompleteUnit R) (hx : 0 ≤ x) (xy : x ≤ y) :
    0 ≤ I g y-I g x ∧ I g y-I g x ≤ (y-x)*M := by
  have d (a : R) (h : 0 ≤ a) := lowerable hc (show Box a M g from fun t ht => p t ht.1) h
  have v := interval (d _ hx) (d _ (le_trans hx xy)) hx xy (fun y i _ => p y (le_trans hx i))
  grind

theorem GlobalBox.primitive (p : GlobalBox M g) (hc : CompleteUnit R) :
    I (I g) 0=0 ∧ D (I (I g)) (I g) := by
  have d (x : R) (hx : 0 ≤ x) :=
    lowerable hc ((show Box x M g from fun t ht => p t ht.1).map hc) hx
  refine ⟨(d _ (le_refl _)).zero,?_⟩
  have l := p 0 (le_refl _)
  have err (x : R) (hx : 0 ≤ x) (h : R) (a : 0 ≤ x+h) :
      -h^2*M ≤ I (I g) (x+h)-I (I g) x-h*I g x ∧
      I (I g) (x+h)-I (I g) x-h*I g x ≤ h^2*M := by
    by_cases b : 0 ≤ h
    · have c := interval (s:=I g x) (t:=I g x+h*M) (d _ hx) (d _ a) hx (by grind)
        (by
          intro y i j
          have r := p.bounds hc hx i
          have := mul_le_mul_of_nonneg_right j (le_trans l.1 l.2)
          grind)
      have := mul_nonneg (sq_nonneg (a:=h)) (le_trans l.1 l.2)
      grind
    have c := interval (s:=I g x+h*M) (t:=I g x) (d _ a) (d _ hx) a (by grind)
      (by
        intro y i j
        have r := p.bounds hc (le_trans a i) j
        have := mul_le_mul_of_nonneg_right i (le_trans l.1 l.2)
        grind)
    have := mul_nonneg (sq_nonneg (a:=h)) (le_trans l.1 l.2)
    grind
  exact Mix.derivative (fun x hx => ⟨M,le_trans l.1 l.2,err x hx⟩)

#print axioms GlobalBox.primitive
end Short.Vol
