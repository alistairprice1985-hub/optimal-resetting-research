import PrismNear
import PrismEnergy
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

structure Seed (K : R) (P S V W : Jet R) : Prop where
  offset : 0≤K⁻¹*P.v ∧ K⁻¹*P.v≤2
  path : 0≤S.v ∧ S.v≤2
  via : 0≤V.v ∧ V.v≤2
  both : 0≤W.v ∧ W.v≤4

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

theorem Physical.seed (hc : CompleteUnit R) (k : 0<K) (a : 0≤t) (y : 2*K*t≤1) :
    Seed K (P t) (T t).S (High.via (T₁ t) (T₂ t)) (High.both (T₁ t) (T₂ t)) := by
  have h := p₀.solution.1
  obtain ⟨x,g,j,_⟩ := h.lengths
  have z := h.ceiling.1
  have Y := h.floor.1
  have o := offsetData (p₀.offset hc Y) z a y
  obtain ⟨i₀,i₁⟩ := YLow.seriesBound o.val
  have l := le_of_lt (inv_pos_iff.mpr k)
  have j₀ := mul_le_mul_of_nonneg_left i₁ l
  rw [Field.inv_mul_cancel (show K≠0 by grind)] at j₀
  obtain ⟨_,_,p,q⟩ := p₀.path.near hc (le_refl _) z a y
  obtain ⟨i,w,u,v⟩ := p₀.first.near hc (by grind)
    (fun _ e => z _ ⟨e.1,by have := e.2; grind⟩) a y
  obtain ⟨_,_,u₁,v₁⟩ := p₀.second.near hc (by grind)
    (fun _ e => z _ ⟨by have := e.1; grind,by have := e.2; grind⟩) a y
  obtain ⟨h₀,h₁⟩ := pairCap u (by grind) u₁ (by grind)
  exact ⟨⟨mul_nonneg l i₀,by grind⟩,⟨p,by grind⟩,pairCap i w u₁ (by grind),
    ⟨h₀,show (T₁ t).S.v*(T₂ t).S.v≤4 by grind⟩⟩

theorem Physical.formula (hc : CompleteUnit R) (ht : 0<t) :
    m 0 t=(P t).v+(T t).S.v*(U t).v+
      ((High.via (T₁ t) (T₂ t)).v+(High.both (T₁ t) (T₂ t)).v*(t*(U t).v))*(V t).v := by
  have a := p₀.jets t ht
  rw [←(combine hc p₀.solution.1.lengths.2.2.1 p₀.first p₀.second p₀.path ht).2.2] at a
  exact congrArg Jet.v a

theorem Physical.upperAt (hc : CompleteUnit R) (k : 0<K) (v : 0<s) (w : 2*s≤1) :
    Witness.UpperAt (Witness.normalized K m 0 s) s := by
  have l := inv_pos_iff.mpr k
  have t := mul_pos l v
  have d := Field.mul_inv_cancel (show K≠0 by grind)
  obtain ⟨a,b,c,d'⟩ := p₀.seed hc k (le_of_lt t) (by
    rw [Semiring.mul_assoc 2,←Semiring.mul_assoc K,d,Semiring.one_mul]; exact w)
  obtain ⟨x,p⟩ := p₀.behind.cap k v
  obtain ⟨y,q⟩ := p₀.other.cap k v
  refine ⟨_,_,_,_,_,_,a.1,a.2,b.1,b.2,c.1,c.2,d'.1,d'.2,x,y,p,q,?_⟩
  unfold Witness.normalized Witness.resize
  rw [Semiring.pow_zero,p₀.formula hc t]
  grind

#print axioms Physical.upperAt

end Prism
