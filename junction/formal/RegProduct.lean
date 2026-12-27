import RegParts
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K A B : R} {f g u v w F G h : R → R}

def flux (F G f g : R → R) := fun x => F x*g x+G x*f x

theorem Pr.flux_ok (p : Pr L F f) (q : Pr L G g) (hc : CompleteUnit R) :
    Reg L (flux F G f g) := ((p.reg hc).mul q.ok).add ((q.reg hc).mul p.ok)

theorem Pr.flux_error (p : Pr L F f) (q : Pr L G g) (hc : CompleteUnit R)
    (s : 0 < A) (t : 0 < B)
    (l : ∀ y, Inside L y → -A ≤ f y ∧ f y ≤ A)
    (m : ∀ y, Inside L y → -B ≤ g y ∧ g y ≤ B)
    (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ L) (ax : a ≤ x) (xb : x ≤ b) :
    -((2*A*B)*(b-a)) ≤ flux F G f g x - F a*g x-G b*f x ∧
    flux F G f g x-F a*g x-G b*f x ≤ (2*A*B)*(b-a) := by
  have i : Inside L x := ⟨le_trans ha ax,le_trans xb hb⟩
  have j := sand (m _ i) (p.lip hc l ha ax i.2)
  have k := sand (l _ i) (q.lip hc m i.1 xb hb)
  have := mul_nonneg (le_of_lt (mul_pos s t)) (show 0 ≤ b-a by grind)
  unfold flux
  grind

theorem Pr.product (p : Pr L F f) (q : Pr L G g) (hc : CompleteUnit R) :
    Pr L (fun t => F t*G t) (flux F G f g) := by
  have h := p.flux_ok q hc
  refine ⟨h,?_⟩
  obtain ⟨A,s,l⟩ := p.ok.bound
  obtain ⟨B,t,m⟩ := q.ok.bound
  intro x hx
  have z := constantOfSquare (F:=fun u => F u*G u-I (flux F G f g) u) hc hx.1
    (K:=2*A*B) (by have := mul_pos s t; grind) (by
      intro a b ha ab hb
      have i : Inside L a := ⟨ha,le_trans ab (le_trans hb hx.2)⟩
      have j : Inside L b := ⟨le_trans ha ab,le_trans hb hx.2⟩
      have u := trap (s:=F a) (t:=G b) (K:=2*A*B*(b-a)) hc q.ok p.ok h ha ab j.2
        (fun _ ax xb => p.flux_error q hc s t l m ha ab j.2 ax xb)
      rw [show I f b=F b-F 0 by have := p.eqn b j; grind,
          show I f a=F a-F 0 by have := p.eqn a i; grind,
          show I g b=G b-G 0 by have := q.eqn b j; grind,
          show I g a=G a-G 0 by have := q.eqn a i; grind] at u
      grind)
  dsimp only at z
  rw [h.zero hc (le_trans hx.1 hx.2)] at z
  grind

theorem Pr.parts (p : Pr L F f) (q : Pr L G g) (hc : CompleteUnit R)
    (hx : Inside L x) :
    I (fun z => F z*g z) x+I (fun z => G z*f z) x=F x*G x-F 0*G 0 := by
  have e := (p.product q hc).eqn x hx
  have h : Reg L (fun z => F z*g z) := (p.reg hc).mul q.ok
  have k : Reg L (fun z => G z*f z) := (q.reg hc).mul p.ok
  unfold flux at e
  rw [h.addI k hc hx] at e
  grind

#print axioms Pr.parts
end Short.RI
