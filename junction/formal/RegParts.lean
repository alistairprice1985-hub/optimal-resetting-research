import RegTrace
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K A B : R} {f g u v w F G h : R → R}

theorem Pr.reg (p : Pr L F f) (hc : CompleteUnit R) : Reg L F := ofBV (p.bv hc)

theorem Pr.eq (p : Pr L F f) (hc : CompleteUnit R) (q : Reg L g)
    (e : ∀ t, Inside L t → f t=g t) : Pr L F g := by
  refine ⟨q,?_⟩
  intro t ht
  rw [←p.ok.equalI q hc ht e,p.eqn _ ht]

theorem Pr.plus (p : Pr L F f) (q : Pr L G g) (hc : CompleteUnit R) :
    Pr L (fun x => F x+G x) (fun x => f x+g x) := by
  refine ⟨p.ok.add q.ok,?_⟩
  intro x hx
  rw [p.ok.addI q.ok hc hx,p.eqn _ hx,q.eqn _ hx]
  grind

theorem Pr.minus (p : Pr L F f) (q : Pr L G g) (hc : CompleteUnit R) :
    Pr L (fun x => F x-G x) (fun x => f x-g x) := by
  refine ⟨p.ok.sub q.ok,?_⟩
  intro x hx
  rw [p.ok.subI q.ok hc hx,p.eqn _ hx,q.eqn _ hx]
  grind

theorem Pr.scale (p : Pr L F f) (hc : CompleteUnit R) (t : R) :
    Pr L (fun x => t*F x) (fun x => t*f x) := by
  refine ⟨p.ok.scale _,?_⟩
  intro x hx
  rw [p.ok.scaleI hc t hx,p.eqn _ hx]
  grind

theorem trap (hc : CompleteUnit R) (hf : Reg L f) (hg : Reg L g)
    {h : R → R} (hh : Reg L h) {s t : R} (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ L)
    (localized : ∀ x, a ≤ x → x ≤ b →
      -K ≤ h x-s*f x-t*g x ∧ h x-s*f x-t*g x ≤ K) :
    -((b-a)*K) ≤ I h b-I h a-s*(I f b-I f a)-t*(I g b-I g a) ∧
    I h b-I h a-s*(I f b-I f a)-t*(I g b-I g a) ≤ (b-a)*K := by
  have i : Inside L a := ⟨ha,le_trans ab hb⟩
  have j : Inside L b := ⟨le_trans ha ab,hb⟩
  have u := hh.sub (hf.scale s)
  have v := u.sub (hg.scale t)
  have l := interval (v.integral hc i) (v.integral hc j) ha ab localized
  rw [u.subI (hg.scale t) hc i,u.subI (hg.scale t) hc j,hh.subI (hf.scale s) hc i,
    hh.subI (hf.scale s) hc j,hf.scaleI hc s i,hf.scaleI hc s j,
    hg.scaleI hc t i,hg.scaleI hc t j] at l
  grind

theorem Pr.lip (p : Pr L F f) (hc : CompleteUnit R)
    (k : ∀ x, Inside L x → -K ≤ f x ∧ f x ≤ K)
    (l : 0 ≤ a) (u : a ≤ b) (w : b ≤ L) :
    -(K*(b-a)) ≤ F b-F a ∧ F b-F a ≤ K*(b-a) := by
  have := p.increment hc l u w (fun t i j => k _ ⟨le_trans l i,le_trans j w⟩)
  grind

theorem constantOfSquare (hc : CompleteUnit R) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (p : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L →
      -((b-a)*((b-a)*K)) ≤ F b-F a ∧ F b-F a ≤ (b-a)*((b-a)*K)) : F L=F 0 := by
  have inc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → a*K ≤ b*K :=
    fun _ _ _ ab _ => mul_le_mul_of_nonneg_right ab hk
  have := patchVariation (F:=fun t => t*K) (g:=F) hc hl inc
    (fun a b l h u => by have := p a b l h u; grind)
  have := patchVariation (F:=fun t => t*K) (g:=fun t => -F t) hc hl inc
    (fun a b l h u => by have := p a b l h u; grind)
  grind

#print axioms constantOfSquare
end Short.RI
