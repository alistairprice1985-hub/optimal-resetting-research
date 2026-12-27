import BarrierCapHit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}
open Arbor Short.RI Short.Vol
variable {W₁ W₂ U₁ U₂ V₁ V₂ : Arbor.Tree R}
variable {F₁ F₂ : R → R}

def lePot (L r s : R) (f g : R → R) := ∀ x,Inside L x → r*f x≤s*g x
def changeAt (r s : R) (F G : R → R) := fun x=>s*G x-r*F x

theorem compEdge (hc : CompleteUnit R) (p : Poisson L r w₁ (fun _=>1) F f)
    (q : Poisson L s w₂ (fun _=>1) G g) (l : lePot L r s w₁ w₂)
    (n : Nonneg L (BarrierCap.dif s (fun _=>1) G)) (i : 0<r) :
    Arbor.Edge L (changeAt r s F G) (changeAt r s f g) := by
  refine ⟨p.length,(q.position.scale hc s).minus (p.position.scale hc r) hc,_,r,
    (q.slope.scale hc s).minus (p.slope.scale hc r) hc,i,?_⟩
  intro x u t
  have e:=mul_le_mul_of_nonneg_right (l x u) (n x u)
  have b:=mul_nonneg (mul_nonneg (le_of_lt i) (show 0≤w₁ x-1 by have :=p.floor x u;grind))
    (show 0≤ -changeAt r s F G x by grind)
  unfold BarrierCap.dif changeAt at *
  grind (ematch := 0)

def listed (c b d e r s : R) (W₁ W₂ : Arbor.Tree R) : Prop :=
  lePot c r s W₁.trunk W₂.trunk ∧ lePot b r s W₁.bridge W₂.bridge ∧
  lePot d r s W₁.back W₂.back ∧ lePot e r s W₁.side W₂.side

def gapTree (r s : R) (U V : Arbor.Tree R) : Arbor.Tree R :=
  ⟨changeAt r s U.trunk V.trunk,changeAt r s U.bridge V.bridge,
    changeAt r s U.back V.back,changeAt r s U.side V.side⟩

theorem compTree (hc : CompleteUnit R)
    (p : Equation c b d e r W₁ (unit R) U₁ V₁)
    (q : Equation c b d e s W₂ (unit R) U₂ V₂)
    (l : listed c b d e r s W₁ W₂)
    (n : Each c b d e (BarrierCap.difTree s (unit R) U₂)) (i : 0<r) :
    Each c b d e (gapTree r s U₁ U₂) := by
  obtain ⟨u,v,y,z⟩:=l
  obtain ⟨a₀,a₁,a₂,a₃⟩:=n
  refine tree hc (V:=gapTree r s V₁ V₂) ?_
    (compEdge hc p.trunk q.trunk u a₀ i) (compEdge hc p.bridge q.bridge v a₁ i)
    (compEdge hc p.back q.back y a₂ i) (compEdge hc p.side q.side z a₃ i)
  refine ⟨?_,?_,fun _=>?_,fun _=>?_⟩
  · obtain ⟨⟨w,x⟩,j,k,t⟩:=p.joined
    obtain ⟨⟨w',x'⟩,j',k',t'⟩:=q.joined
    constructor <;>dsimp only [gapTree,changeAt]
    · rw [←w,←x,←w',←x'];grind
    · rw [j,j']
    · rw [k,k'];grind
    rw [t,t']
  · dsimp only [gapTree,changeAt];rw [p.target,q.target];grind
  · dsimp only [gapTree,changeAt];rw [p.reflecting.1,q.reflecting.1];grind
  dsimp only [gapTree,changeAt];rw [p.reflecting.2,q.reflecting.2];grind
#print axioms compTree

end FarArm

