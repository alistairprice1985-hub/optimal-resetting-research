import VolOp
import VolPositive
import VolPath
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {L r a b c : R} {w f g h u : R → R} {U V : R → R → R}

/-- Spatial equation only. There are no assumptions on r derivatives,
monotonicity, positivity or power series. -/
def Solution (L : R) (w : R → R) (a b : R) (U : R → R → R) :=
  ∀ r, 0 ≤ r → ∃ g h, D (U r) g ∧ D g h ∧ U r 0=a ∧ g 0=b ∧
    ∀ x, Inside L x → h x=r*w x*U r x

theorem equation (hc : CompleteUnit R) (s : Speed L w)
    (d : D f g) (k : D g h) (base : D u (fun _ => b))
    (e : f 0=u 0) (j : g 0=b)
    (ode : ∀ x, Inside L x → h x=r*w x*f x) :
    ∀ x, Inside L x → f x=u x+r*I (I (wt w f)) x := by
  have p : Regular (wt w f) := by
    obtain ⟨v,dw⟩ := s.regular
    exact ⟨_,dw.mul d⟩
  obtain ⟨i,dp⟩ := ftc hc p
  obtain ⟨l,dq⟩ := ftc hc (show Regular (I (wt w f)) from ⟨_,dp⟩)
  have first : ∀ x, Inside L x → g x=b+r*I (wt w f) x := by
    apply sameD hc k ((D.const b).add (scaled r dp))
    · unfold scale; rw [i,j]; grind
    intro x hx
    unfold scale wt
    rw [ode x hx]
    grind
  apply sameD hc d (base.add (scaled r dq))
  · unfold scale; rw [l,e]; grind
  intro x hx
  unfold scale
  exact first x hx

theorem toVolterra (hc : CompleteUnit R) (hl : 0 < L)
    (s : Speed L w) (q : Solution L w (u 0) b U)
    (base : D u (fun _ => b)) (nu : Nonneg L u) (nb : 0 ≤ b)
    (p : 0 < u 0 ∨ 0 < b) : Solves (kernel hc s).op u U := by
  refine ⟨⟨_,base⟩,nu,?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨g,h,d,_⟩ := q r hr
    exact ⟨g,d⟩
  · intro r hr
    obtain ⟨g,h,d,k,e,j,ode⟩ := q r hr
    apply positive hc hl d k
    · rw [e]; exact nu 0 ⟨le_refl _,le_of_lt hl⟩
    · rw [j]; exact nb
    · rw [e,j]; exact p
    intro x hx y
    rw [ode x hx]
    exact mul_nonneg (mul_nonneg hr (le_trans zero_le_one (s.floor _ hx))) y
  · intro r hr
    obtain ⟨g,h,d,_⟩ := q r hr
    obtain ⟨u,v,l⟩ := bounded hc d (le_of_lt hl)
    have nn := sq_nonneg (a:=v)
    have t := sq_nonneg (a:=v-1)
    exact ⟨1+v^2,by grind,fun x hx => le_trans (l x hx).2 (by grind)⟩
  intro r hr
  obtain ⟨g,h,d,k,e,j,ode⟩ := q r hr
  exact equation hc s d k base e j ode

structure Transfer (L : R) (w : R → R) (C S : R → R → R) : Prop where
  speed : Speed L w
  cos : Solution L w 1 0 C
  sin : Solution L w 0 1 S

theorem Transfer.pair (hc : CompleteUnit R) (hl : 0 < L) (p : Transfer L w U V) :
    Pair (kernel hc p.speed) U V := by
  have e : (mono 0 : R → R) = (fun _ => 1) := by
    funext x; unfold mono; rw [Semiring.pow_zero]
  have z : (mono 1 : R → R) = (fun x => x) := by
    funext x; unfold mono; rw [Semiring.pow_succ,Semiring.pow_zero]; grind
  constructor
  · rw [e]
    exact toVolterra hc hl p.speed p.cos (D.const 1) (by intro _ _; grind)
      (le_refl _) (Or.inl zero_lt_one)
  rw [z]
  exact toVolterra hc hl p.speed p.sin D.id (fun _ h => h.1)
    zero_le_one (Or.inr zero_lt_one)

theorem physical (hc : CompleteUnit R) {v : R → R} {C S A B : R → R → R}
    (u : Transfer 1 w C S) (z : Transfer c v A B)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (same : ∀ x, Inside c x → v x=w (b+x)) :
    ∃ P T V W, Matches b c C S B P T V W := by
  exact path hc (show Path b c (kernel hc u.speed) (kernel hc z.speed) C S A B from
    ⟨hb,hl,unit,u.pair hc zero_lt_one,z.pair hc hl,same⟩)

#print axioms toVolterra
#print axioms physical
end Short.Vol
