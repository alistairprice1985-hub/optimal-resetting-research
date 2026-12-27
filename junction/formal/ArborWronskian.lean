import ArborIV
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

structure Hom (L s : R) (ρ F f : R → R) : Prop where
  value : Pr L F f
  deriv : Pr L f (fun x => s*ρ x*F x)

theorem Hom.ofZero (p : Poisson L s ρ (fun _ => 0) F f) : Hom L s ρ F f := by
  refine ⟨p.position,?_⟩
  rw [show (fun x => s*ρ x*F x)=(fun x => ρ x*(s*F x-0)) by funext x; grind]
  exact p.slope

def hit (s : R) (F : R → R) := fun x => 1-s*F x
def slope (s : R) (f : R → R) := fun x => 0-s*f x

theorem Hom.hit (p : Poisson L s ρ (fun _ => 1) F f) (hc : CompleteUnit R) :
    Hom L s ρ (Arbor.hit s F) (slope s f) := by
  refine ⟨(Pr.const hc 1).minus (p.position.scale hc s) hc,?_⟩
  rw [show (fun x => s*ρ x*Arbor.hit s F x)=(fun x => 0-s*(ρ x*(s*F x-1))) by
    funext x; unfold Arbor.hit; grind]
  exact (Pr.const hc 0).minus (p.slope.scale hc s) hc

theorem Hom.wronskian (p : Hom L s ρ F f) (q : Hom L s ρ G g)
    (hc : CompleteUnit R) (l : 0≤L) :
    F L*g L-f L*G L=F 0*g 0-f 0*G 0 := by
  have k := (p.value.product q.deriv hc).minus (p.deriv.product q.value hc) hc
  have r := k.eqn L ⟨l,le_refl _⟩
  rw [show (fun x => flux F g f (fun x => s*ρ x*G x) x-
    flux f G (fun x => s*ρ x*F x) g x)=(fun _ => 0) by
      funext x; unfold flux; grind,zeroPrim hc ⟨l,le_refl _⟩] at r
  grind

structure Matrix (R : Type) where
  C : R
  S : R
  E : R
  D : R

structure Basis (L s : R) (ρ : R → R) (m : Matrix R) : Prop where
  len : 0≤L
  first : ∃ C E, Hom L s ρ C E ∧ C 0=1 ∧ E 0=0 ∧ C L=m.C ∧ E L=m.E
  second : ∃ S D, Hom L s ρ S D ∧ S 0=0 ∧ D 0=1 ∧ S L=m.S ∧ D L=m.D
  signs : 0≤m.C ∧ 0≤m.S ∧ 0≤m.E ∧ 1≤m.D

theorem basis (hc : CompleteUnit R) (l : 0≤L) (d : Density L ρ) (p : 0<s) :
    ∃ m, Basis L s ρ m := by
  obtain ⟨C,E,c,e,f,x,y⟩ := homogeneous hc l d (le_of_lt p) zero_le_one (le_refl _)
  obtain ⟨S,D,u,a,b,z,w⟩ := homogeneous hc l d (le_of_lt p) (le_refl _) zero_le_one
  exact ⟨⟨C L,S L,E L,D L⟩,l,⟨C,E,Hom.ofZero c,e,f,rfl,rfl⟩,
    ⟨S,D,Hom.ofZero u,a,b,rfl,rfl⟩,x,z,y,w⟩

variable {m : Matrix R}

theorem Basis.path (p : Basis L s ρ m) (q : Hom L s ρ F f) (hc : CompleteUnit R) :
    F 0=m.D*F L-m.S*f L ∧ f 0=m.C*f L-m.E*F L := by
  obtain ⟨C,E,a,b,c,d,e⟩ := p.first
  obtain ⟨S,D,j,k,l,n,t⟩ := p.second
  have := a.wronskian q hc p.len
  have := j.wronskian q hc p.len
  grind

theorem Basis.neumann (p : Basis L s ρ m) (q : Hom L s ρ F f)
    (hc : CompleteUnit R) (z : f L=0) :
    f 0= -(m.E*m.D⁻¹)*F 0 := by
  obtain ⟨i,j⟩ := p.path q hc
  have e : m.D≠0 := by have := p.signs.2.2.2; grind
  rw [i,j,z]
  have := congrArg (fun x => m.E*F L*x) (Field.mul_inv_cancel e)
  grind

#print axioms Basis.neumann

end Arbor
