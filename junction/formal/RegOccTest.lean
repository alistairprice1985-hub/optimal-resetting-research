import RegTree
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI.Occ
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r a b c L K s e t x y m n q : R} {f g u v w h j : R → R}
variable {L₁ L₂ K₁ K₂ : R} {w₁ w₂ : R → R}
variable {bnd : R}

/-- A function on each of the four oriented pieces. Values outside the
piece are extensions only, irrelevant to the assumptions on expectations. -/
structure Obs (R : Type) where
  pre : R → R
  post : R → R
  back : R → R
  side : R → R

def constant (a : R) : Obs R := ⟨fun _ => a,fun _ => a,fun _ => a,fun _ => a⟩
def boundedOn (L bound : R) (f : R → R) :=
  ∀ z, Inside L z → -bound ≤ f z ∧ f z ≤ bound

structure Bound (b c L₁ L₂ bound : R) (F : Obs R) : Prop where
  pre : boundedOn b bound F.pre
  post : boundedOn c bound F.post
  back : boundedOn L₁ bound F.back
  side : boundedOn L₂ bound F.side

def Joins (b : R) (F : Obs R) :=
  F.back 0=F.pre 0 ∧ F.side 0=F.pre b ∧ F.post 0=F.pre b

/-- Spatial generator of the reset process, with F the test function,
U its spatial derivative, G its generator value and x the reset-site
value of F. -/
structure Gen (w : R → R) (L r x : R) (F U G : R → R) : Prop where
  first : Pr L F U
  second : ∃ H, Pr L U H ∧ ∀ z, Inside L z → H z=w z*(G z+r*(F z-x))

/-- Kirchhoff tests and their generator values, stopped upon absorption.
The generator values are continuous at the joins. -/
structure Domain (w w₁ w₂ : R → R) (b c L₁ L₂ r : R) (F U G : Obs R) : Prop where
  values : Joins b F
  pre : Gen w b r (F.pre 0) F.pre U.pre G.pre
  post : Gen (fun z => w (b+z)) c r (F.pre 0) F.post U.post G.post
  back : Gen w₁ L₁ r (F.pre 0) F.back U.back G.back
  side : Gen w₂ L₂ r (F.pre 0) F.side U.side G.side
  balance : U.pre 0+U.back 0=0 ∧ U.post 0+U.side 0=U.pre b
  reflect : U.back L₁=0 ∧ U.side L₂=0
  image : Joins b G
  regular : Regular G.pre ∧ Regular G.post ∧ Regular G.back ∧ Regular G.side

theorem generator (p : Edge w L r 1 f g) (z : s=0) :
    Gen w L r s f g (fun _ => 1) := by
  obtain ⟨a,d,e⟩ := p.second
  refine ⟨p.first,a,d,?_⟩
  intro y hy
  rw [e y hy,z]
  grind

theorem test (q : Mean w w₁ w₂ b c L₁ L₂ r m) :
    ∃ F U, Domain w w₁ w₂ b c L₁ L₂ r F U (constant 1) ∧ F.pre 0=0 ∧ F.post c=m := by
  obtain ⟨f,g,u,v,a,i,x,y,z,⟨j,k,p,d,h,l⟩,⟨J,H,P,D₀,V₀,L₀⟩⟩ := q
  refine ⟨⟨f,u,j,J⟩,⟨g,v,k,H⟩,?_,x,z⟩
  refine ⟨⟨d.trans x.symm,D₀,y⟩,generator a x,generator i x,generator p x,generator P x,?_,
    ⟨l,L₀⟩,⟨rfl,rfl,rfl⟩,⟨_,D.const 1⟩,⟨_,D.const 1⟩,⟨_,D.const 1⟩,⟨_,D.const 1⟩⟩
  dsimp only; grind

#print axioms test
end Short.RI.Occ
