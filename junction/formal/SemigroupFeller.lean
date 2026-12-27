import SemigroupMarkov

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

variable {S₁ S₂:R → Arbor.Tree R → Arbor.Tree R} {o:Spot c b d e}

theorem shiftEdge (a:R) : EdgeC L (pair a f (fun _=>1)) ↔ EdgeC L f := by
  have eq : ∀ y x,pair a f (fun _=>1) y-pair a f (fun _=>1) x=f y-f x :=
    fun y x=>by unfold pair;grind
  simp only [EdgeC,eq]

theorem graphIff : CGraph c b d e U ↔
    EdgeC c U.trunk ∧ EdgeC b U.bridge ∧ EdgeC d U.back ∧ EdgeC e U.side ∧
    U.trunk c=U.bridge 0 ∧ U.trunk c=U.side 0 ∧ U.bridge b=U.back 0 := by
  constructor
  · intro h
    obtain ⟨i,j,k,l,_,⟨a,m⟩,u⟩:=h
    refine ⟨(shiftEdge _).mp i,(shiftEdge _).mp j,(shiftEdge _).mp k,(shiftEdge _).mp l,?_⟩
    dsimp only [center,mix,pair,unit] at a m u
    grind
  rintro ⟨i,j,k,l,a,m,u⟩
  refine ⟨(shiftEdge _).mpr i,(shiftEdge _).mpr j,(shiftEdge _).mpr k,(shiftEdge _).mpr l,?_,?_,?_⟩ <;>
    dsimp only [center,mix,pair,unit] <;>grind

def GenAtZero (c b d e:R) (A:R → Arbor.Tree R → Arbor.Tree R) (U V:Arbor.Tree R) :=
  ∀ ε:R,0<ε → thin (fun t => Close c b d e (t*ε) (A t U) (mix t U V))

theorem Killed.domainGraph (p:Killed c b d e r W S₁)
    (cp:0<c) (a:CGraph c b d e U) (b₀:CGraph c b d e V) :
    GenAtZero c b d e (absorb S₁) U V ↔ C₀ c b d e V ∧ Acts c b d e r W (center U) V := by
  constructor
  · intro x
    have tip : V.trunk 0=0 := by
      apply scalarEq
      intro ε i
      obtain ⟨h,y,w⟩:=x ε i
      have z:=w h y (le_refl _) (.trunk 0 ⟨le_refl _,le_of_lt cp⟩)
      dsimp only [Spot.get] at z
      rw [p.target (le_of_lt y) a] at z
      dsimp only [mix,pair] at z
      constructor <;>apply (mul_le_mul_iff_of_pos_left y).mp <;>grind (ematch:=0)
    obtain ⟨tr,br,ba,si,f,j,k⟩:=graphIff.mp b₀
    have h:C₀ c b d e V:=⟨tr,br,ba,si,tip,⟨f,j⟩,k⟩
    exact ⟨h,(p.generatorGraph a h).mp x⟩
  rintro ⟨h,u⟩
  exact (p.generatorGraph a h).mpr u

/-- Absorbing Feller dynamics on all joined continuous observables.
    Equalities and bounds ignore values outside the physical segments. -/
structure Feller (c b d e r:R) (W:Arbor.Tree R) (A:R → Arbor.Tree R → Arbor.Tree R) : Prop where
  preserves : ∀ t,0≤t → ∀ U,CGraph c b d e U → CGraph c b d e (A t U)
  identity : ∀ U,CGraph c b d e U → Same c b d e (A 0 U) U
  compose : ∀ s t,0≤s → 0≤t → ∀ U,CGraph c b d e U → Same c b d e (A (s+t) U) (A t (A s U))
  linear : ∀ t,0≤t → ∀ U V,CGraph c b d e U → CGraph c b d e V →
    ∀ a,Same c b d e (A t (mix a U V)) (mix a (A t U) (A t V))
  positive : ∀ t,0≤t → ∀ U,CGraph c b d e U → Each c b d e U → Each c b d e (A t U)
  unital : ∀ t,0≤t → Same c b d e (A t (unit R)) (unit R)
  contract : ∀ t,0≤t → ∀ U V,CGraph c b d e U → CGraph c b d e V →
    ∀ ε,Close c b d e ε U V → Close c b d e ε (A t U) (A t V)
  fixed : ∀ t,0≤t → ∀ U,CGraph c b d e U → (A t U).trunk 0=U.trunk 0
  continuous : ∀ U,CGraph c b d e U → ∀ M ε:R,0≤M → 0<ε →
    ∃ δ:R,0<δ ∧ ∀ s t:R,0≤s → s≤t → t≤M → t≤s+δ → Close c b d e ε (A s U) (A t U)
  generator : ∀ U V,CGraph c b d e U → CGraph c b d e V →
    (GenAtZero c b d e A U V ↔ C₀ c b d e V ∧ Acts c b d e r W (center U) V)

theorem Killed.feller (p:Killed c b d e r W S₁) (hc:CompleteUnit R)
    (nw:Network c b d e W) (rr:0≤r) (cp:0<c) :
    Feller c b d e r W (absorb S₁) :=
  ⟨fun _ l _ v=>p.preservesGraph l v,fun _ v=>p.initialGraph v,
   fun _ _ i j _ v=>p.composeGraph i j v,fun _ i _ _ v w=>p.linearGraph hc nw i v w,
   fun _ i _ v=>p.positiveGraph hc nw rr cp i v,fun _ i=>p.preservesOne hc nw i,
   fun _ i _ _ v w _=>p.contractGraph hc nw rr cp i v w,fun _ i _ v=>p.target i v,
   fun _ v _ _ l k=>p.continuousGraph v l k,fun _ _ v w=>p.domainGraph cp v w⟩
#print axioms Killed.feller

end Stopped

