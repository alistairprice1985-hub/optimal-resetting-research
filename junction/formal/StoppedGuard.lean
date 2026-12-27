import StoppedCurves
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R}


def block (a D : R) (U V : Arbor.Tree R) : Arbor.Tree R :=
  ⟨protect a D U.trunk V.trunk,protect a D U.bridge V.bridge,
    protect a D U.back V.back,protect a D U.side V.side⟩

theorem clasp (p : Joined c b U V) (q : Joined c b J T) (a D : R) :
    Joined c b (block a D U J) (block a 0 V T) := by
  obtain ⟨⟨i,j⟩,k,l,m⟩:=p
  obtain ⟨⟨x,y⟩,z,g,h⟩:=q
  constructor <;>dsimp only [block,protect]
  · rw [←i,←j,←x,←y];grind
  · rw [k,z]
  · rw [l,g];grind
  rw [m,h]

theorem Shape.keep (p : Shape c b d e U V J) (q : Equation c b d e h⁻¹ W (feed h⁻¹ r U) A H)
    (v : Clock d r h) (l : 0≤C) (m : a=1 ∨ a= -1)
    (j : Size c b d e B U) (k : Size c b d e C J) (n : 0≤B) :
    Each c b d e (block a ((C+2*r*B)*h) U A) := by
  have i:=j.k 0 ⟨le_refl _,v.base⟩
  have x:=mul_nonneg (mul_nonneg (show (0:R)≤2 by grind) v.charge) n
  have b₀:=mul_nonneg (show 0≤C+2*r*B by grind) (le_of_lt v.pos)
  refine tree v.hc ⟨clasp p.join q.joined _ _,?_,fun _ => ?_,fun _ => ?_⟩
    (p.tr.guard v l m i j.t k.t q.trunk) (p.br.guard v l m i j.j k.j q.bridge)
    (p.ba.guard v l m i j.k k.k q.back) (p.si.guard v l m i j.a k.a q.side)
  · dsimp only [block,protect];rw [p.end0,q.target];grind
  · dsimp only [block,protect];rw [p.tip.1,q.reflecting.1];grind
  dsimp only [block,protect];rw [p.tip.2,q.reflecting.2];grind

theorem withinGuard (p : Nonneg L (protect 1 D f g))
    (q : Nonneg L (protect (-1) D f g)) : within L D (pair (-1) g f) := by
  intro x i
  have := p x i
  have := q x i
  unfold protect pair at *
  grind

theorem Shape.bound (p : Shape c b d e U V J) (q : Equation c b d e h⁻¹ W (feed h⁻¹ r U) A H)
    (v : Clock d r h) (l : 0≤C) (j : Size c b d e B U) (k : Size c b d e C J) (n : 0≤B) :
    Size c b d e ((C+2*r*B)*h) (mix (-1) A U) := by
  obtain ⟨o,a,b₀,c₀⟩:=p.keep q v l (Or.inl rfl) j k n
  obtain ⟨i,r₀,s₀,t₀⟩:=p.keep q v l (Or.inr rfl) j k n
  exact ⟨withinGuard o i,withinGuard a r₀,withinGuard b₀ s₀,withinGuard c₀ t₀⟩
#print axioms Shape.bound

end Stopped
