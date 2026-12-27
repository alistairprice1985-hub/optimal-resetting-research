import PrismScaled
import PrismRoad
import PrismSeed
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

structure ModelMap (K : R) (P : R → Jet R) (T T₁ T₂ : R → High.Block R)
    (U V : R → Jet R) (p s v w x y : Map R) : Prop where
  basal : Scaled K K⁻¹ P p
  full : Scaled K 1 (fun t => (T t).S) s
  via : Scaled K 1 (fun t => High.via (T₁ t) (T₂ t)) v
  both : Scaled K 1 (fun t => High.both (T₁ t) (T₂ t)) w
  back : Signal K U x
  side : Signal K V y

def plane (p s v w x y : Map R) : Map R :=
  fun z => p z+s z*x z+v z*y z+w z*(z*x z*y z)

theorem mapExists (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hc : CompleteUnit R) (k : 0<K) :
    ∃ p s v w x y, ModelMap K P T T₁ T₂ U V p s v w x y := by
  obtain ⟨_,_,q⟩ := regPair hc p₀.path.length p₀.path.density
  have f := lift hc (q.cos.entire (endpoint p₀.path.length)).offset (p₀.offset hc p₀.path.density)
  obtain ⟨_,_,_,s⟩ := p₀.path.extend hc
  obtain ⟨_,_,x,y⟩ := p₀.first.extend hc
  obtain ⟨_,_,_,z⟩ := p₀.second.extend hc
  obtain ⟨_,a⟩ := f.rescale k (le_of_lt (inv_pos_iff.mpr k))
  obtain ⟨_,b⟩ := s.rescale k zero_le_one
  obtain ⟨_,c⟩ := (x.times z).rescale k zero_le_one
  obtain ⟨_,d⟩ := (y.times z).rescale k zero_le_one
  obtain ⟨_,i⟩ := signal p₀.behind k
  obtain ⟨_,j⟩ := signal p₀.other k
  exact ⟨_,_,_,_,_,_,a,b,c,d,i,j⟩

variable {p' s' v' w' x' y' : Map R}

theorem ModelMap.regular (p : ModelMap K P T T₁ T₂ U V p' s' v' w' x' y') (n : Nat) :
    Bridge.Family Slit n (plane p' s' v' w' x' y') :=
  ((p.basal.hol.family.add (p.full.hol.family.mul (p.back.regular n))).add
    (p.via.hol.family.mul (p.side.regular n))).add
      (p.both.hol.family.mul ((Bridge.Entire.id.family.mul (p.back.regular n)).mul
        (p.side.regular n)))

theorem ModelMap.realAxis (p : ModelMap K P T T₁ T₂ U V p' s' v' w' x' y')
    (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hc : CompleteUnit R) (k : 0<K) (ht : 0<t) :
    plane p' s' v' w' x' y' (real t)=real (Witness.normalized K m 0 t) := by
  unfold plane Witness.normalized Witness.resize
  rw [p.basal.realAxis _ ht,p.full.realAxis _ ht,p.via.realAxis _ ht,p.both.realAxis _ ht,
    p.back.realAxis _ ht,p.side.realAxis _ ht,Semiring.pow_zero,
    p₀.formula hc (mul_pos (inv_pos_iff.mpr k) ht)]
  apply Bridge.ext <;> simp <;> grind

end Prism
