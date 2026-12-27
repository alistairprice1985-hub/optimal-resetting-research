import ArborShoot
import ArborEnergy
import BridgeEnergy
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {m : Matrix R} {o : Face}

def top (o : Face) (m : Matrix R) :=
  match o with
  | .left => m.C
  | .right => m.D
  | .free => m.E

def bot (o : Face) (m : Matrix R) :=
  match o with
  | .free => m.C
  | _ => m.S

theorem contact (p : Basis L s ρ m) (hc : CompleteUnit R)
    (h : Density L ρ) (l : 0<L) (hs : 0<s) (o : Face) :
    ∃ F f, Hom L s ρ F f ∧ Fit o L F f ∧ 0<bot o m ∧
      top o m=current o L f*bot o m := by
  obtain ⟨u,v⟩ := p.positive hc h l hs
  have S := Field.inv_mul_cancel (show m.S≠0 by grind)
  have C := Field.inv_mul_cancel (show m.C≠0 by grind)
  cases o with
  | left =>
    obtain ⟨F,f,a,b,c,d,_⟩ := p.shoot hc 1 (-m.C*m.S⁻¹)
    have := congrArg (fun x => m.C*x) S
    exact ⟨F,f,a,⟨b,by grind⟩,v,by unfold top bot current; grind⟩
  | right =>
    obtain ⟨F,f,a,b,c,d,e⟩ := p.shoot hc 0 m.S⁻¹
    have := congrArg (fun x => m.D*x) S
    exact ⟨F,f,a,⟨b,by grind⟩,v,by unfold top bot current; grind⟩
  | free =>
    obtain ⟨F,f,a,b,c,d,e⟩ := p.shoot hc m.C⁻¹ 0
    have := congrArg (fun x => m.E*x) C
    exact ⟨F,f,a,⟨c,by grind⟩,u,by unfold top bot current; grind⟩

theorem touch {M : R → Matrix R} {x' y' : YLow.Jet R}
    (hc : CompleteUnit R) (h : Density L ρ) (l : 0<L) (hs : 0<s)
    (p : ∀ t, 0<t → Basis L t ρ (M t))
    (u : Moments.Der (fun x => top o (M x)) f) (v : Moments.Der (fun x => bot o (M x)) g)
    (e : top o (M s)=x'.v) (k : bot o (M s)=y'.v)
    (i : f s=x'.d) (j : g s=y'.d) : Bridge.Touch s x' y' := by
  obtain ⟨F,H,q,y,_,c⟩ := contact (p s hs) hc h l hs o
  obtain ⟨a,b⟩ := densities h hc q
  have w := le_of_lt l
  refine ⟨_,_,_,_,u,v,e,k,i,j,I (square H) L,I (mass ρ F) L,
    iPos a hc w (fun x _ => sq_nonneg (a:=H x)),
    iPos b hc w (fun x z => mul_nonneg (le_trans zero_le_one (h.floor _ z))
      (sq_nonneg (a:=F x))),?_,?_⟩
  · rw [c,energyValue h hc w q y]
  intro t ht
  obtain ⟨J,G,v',d,r,z⟩ := contact (p t ht) hc h l ht o
  rw [z]
  exact mul_le_mul_of_nonneg_right (energyUpper h hc w q y v' d ht) (le_of_lt r)

#print axioms touch

end Arbor
