import FixedOffset
import FixedTail
import PrismPlane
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

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}


variable {p' s' v' w' x' y' : Map R}


structure FixedSignal (K s a : R) (U : R → Jet R) (f : Map R) : Prop where
  realAxis : ∀ t,0<t → f (real (K*t))=real (K⁻¹*(U t).v)
  regular : ∀ n, Bridge.Family Slit n f
  growth : ∀ z : C R,a≤4*z.re →
      mag (f (z*z))≤(256*mag z*mag z*(a^2)⁻¹)^2*(K⁻¹*(U s).v)

structure Centered (K s a : R) (P : R → Jet R) (T T₁ T₂ : R → High.Block R)
    (U V : R → Jet R) (p s' v w x y : Map R) : Prop where
  basal : Scaled K 1 (residual P) p
  full : Scaled K K (fun t => (T t).S) s'
  via : Scaled K K (fun t => High.via (T₁ t) (T₂ t)) v
  both : Scaled K K (fun t => High.both (T₁ t) (T₂ t)) w
  back : FixedSignal K s a U x
  side : FixedSignal K s a V y

theorem centerExists (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hc : CompleteUnit R) (k : 0<K) (sp : 0<s) (ap : 0<a) (eq : a^2=K*s) :
    ∃ p u v w x y, Centered K s a P T T₁ T₂ U V p u v w x y := by
  obtain ⟨_,_,f⟩ := p₀.fixedBasal hc
  obtain ⟨_,_,_,g⟩ := p₀.path.extend hc
  obtain ⟨_,_,x,y⟩ := p₀.first.extend hc
  obtain ⟨_,_,_,z⟩ := p₀.second.extend hc
  obtain ⟨_,a⟩ := f.rescale k zero_le_one
  obtain ⟨_,b⟩ := g.rescale k (le_of_lt k)
  obtain ⟨_,c⟩ := (x.times z).rescale k (le_of_lt k)
  obtain ⟨_,d⟩ := (y.times z).rescale k (le_of_lt k)
  obtain ⟨_,i,j,l⟩ := p₀.behind.fixedTail k sp ap eq
  obtain ⟨_,u,v,w⟩ := p₀.other.fixedTail k sp ap eq
  exact ⟨_,_,_,_,_,_,a,b,c,d,⟨i,j,l⟩,⟨u,v,w⟩⟩

theorem Centered.regular (j : Centered K s a P T T₁ T₂ U V p' s' v' w' x' y') (n : Nat) :
    Bridge.Family Slit n (plane p' s' v' w' x' y') :=
  ((j.basal.hol.family.add (j.full.hol.family.mul (j.back.regular n))).add
    (j.via.hol.family.mul (j.side.regular n))).add
      (j.both.hol.family.mul ((Bridge.Entire.id.family.mul (j.back.regular n)).mul
        (j.side.regular n)))

#print axioms centerExists

end Prism
