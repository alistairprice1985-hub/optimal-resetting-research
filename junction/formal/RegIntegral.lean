import RegTent
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

theorem intervalMono (hc : CompleteUnit R) (p : Reg L f) (q : Reg L g)
    (l : 0 ≤ a) (m : a ≤ b) (t : b ≤ L)
    (v : ∀ x, a ≤ x → x ≤ b → f x ≤ g x) :
    I f b-I f a ≤ I g b-I g a := by
  have := rise hc ((Pr.primitive q hc).minus (Pr.primitive p hc) hc) l m t
    (by intro x i j; have := v x i j; grind)
  grind

theorem constantI (hc : CompleteUnit R) (hx : 0 ≤ x) (a : R) :
    I (fun _ => a) x=x*a := by
  have p := (Pr.affine hc x 0 a).eqn x (endpoint hx)
  grind

theorem linearI (hc : CompleteUnit R) (hx : 0 ≤ x) :
    2*I (fun t => t) x=x^2 := by
  have q := (idPr hc x).parts (idPr hc x) hc (endpoint hx)
  simp only [Semiring.mul_one] at q
  grind

noncomputable def dar (hc : CompleteUnit R) (n : R) : InverseArm.Integral R n where
  ok := Reg n
  A a b f := I f b-I f a
  constant := fun c => regularC c
  line := (idPr hc n).reg hc
  hat := fun _ h _ => (hatPr hc h n).reg hc
  add := fun _ _ p q => p.add q
  mul := fun _ _ p q => p.mul q
  mono := fun _ _ _ _ l m t p q v => intervalMono hc p q l m t v
  piece := by intros; grind
  unit := by
    intro a b c l m _
    rw [constantI hc l,constantI hc (le_trans l m)]; grind
  linear := by
    intro a b l m _
    have := linearI hc l
    have := linearI hc (le_trans l m)
    grind
  sum := by
    intro a b f g l m t p q
    rw [p.addI q hc ⟨l,le_trans m t⟩,p.addI q hc ⟨le_trans l m,t⟩]
    grind
  scale := by
    intro a b c f l m t p
    rw [p.scaleI hc c ⟨l,le_trans m t⟩,p.scaleI hc c ⟨le_trans l m,t⟩]
    grind

theorem dar_apply (hc : CompleteUnit R) (p : Reg n f) (h : 0 ≤ n) (x : R) :
    (dar hc n).A 0 x f=I f x := by
  change I f x-I f 0=_
  rw [p.zero hc h]
  grind

theorem quadratic (hc : CompleteUnit R) (n : R) : InverseArm.Quadratic (dar hc n) := by
  intro t l k
  have p := idPr hc n
  have q := p.parts (p.product p hc) hc ⟨le_of_lt l,k⟩
  have z : Reg n (fun t => t*t) := (p.reg hc).mul (p.reg hc)
  rw [dar_apply hc z (le_trans (le_of_lt l) k)]
  have h : (fun x : R => x*flux (fun z => z) (fun z => z) (fun _ => 1) (fun _ => 1) x)=
      (fun x : R => 2*(x*x)) := by funext x; unfold flux; grind
  simp only [h,Semiring.mul_one] at q
  rw [z.scaleI hc 2 ⟨le_of_lt l,k⟩] at q
  grind

#print axioms quadratic

end Short.RI
