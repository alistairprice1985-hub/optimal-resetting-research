import SoftBarrierInstall
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust Optical.Taper
namespace Position
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {hc : CompleteUnit R}

variable {w' g' : R → R} {Z' : Nat → R} {N ϕ ϑ ξ ζ ι κ L₁ L₂ B₁ B₂ a₁ a₂ τ : R}
structure Bounds (b c r P S V W : R) : Prop where
  left : 0<b
  last : 0<c
  unit : b+c=1
  rate : 0≤r
  origin : 0≤P
  path : 1≤S
  bend : c≤V
  cross : b*c≤W
  low : 0<r → 4*r≤1 → P≤2 ∧ S≤2 ∧ V≤2 ∧ W≤2*b*c

structure Route (hc : CompleteUnit R) (b c : R) (C S X Y : R → R → R)
    (P T V W : R → Jet R) : Prop where
  first : 0<b
  last : 0<c
  unit : b+c=1
  path : Path b c (kernel hc unitDensity) (kernel hc (regSuffix unitDensity (le_of_lt first) unit))
    C S X Y
  match₀ : Matches b c C S Y P T V W

theorem route (hc : CompleteUnit R) (a : 0<b) (j : 0<c) (l : b+c=1) :
    ∃ C S X Y P T V W, Route hc b c C S X Y P T V W := by
  obtain ⟨C,S,X,Y,P,T,V,W,p,z⟩ := regPath hc unitDensity (le_of_lt a) j l
  exact ⟨C,S,X,Y,P,T,V,W,a,j,l,p,z⟩

variable {hc : CompleteUnit R}
namespace Route
variable (p : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
include p

theorem bounds (l : 0≤r) : Bounds b c r (P₀ r).v (T₀ r).v (V₀ r).v (W₀ r).v := by
  obtain ⟨_⟩ := Bridge.metric hc
  obtain ⟨p₀,s,v,w⟩ := p.match₀.identify r l
  obtain ⟨_,_,u,a,m⟩ := Optical.Taper.pathDown p.path l
  have y := p.first
  have z := p.last
  have i := p.unit
  have j := mul_nonneg (le_of_lt (mul_pos y z)) l
  refine ⟨y,p.last,i,l,?_,by rw [←s];exact u,by rw [v];exact a,?_,?_⟩
  · have := p.match₀.mean.growing _ l;grind
  · rw [w];grind
  intro r₀ sm
  obtain ⟨_,d,dk,_,e⟩ := pair p.path.full (fun _ _ => rfl) l sm
    (endpoint zero_le_one) (le_refl _)
  obtain ⟨i₁,j₁,_,i₂,j₂⟩ := pair p.path.full (fun _ _ => rfl) l sm
    (show Inside 1 b from ⟨le_of_lt y,by grind⟩) (by grind)
  obtain ⟨_,_,_,i₃,j₃⟩ := pair p.path.suffix (fun _ _ => rfl) l sm
    (endpoint (le_of_lt z)) (by grind)
  rw [←s,v,w]
  refine ⟨?_,by grind,?_,duo i₂ i₃ j₂ j₃⟩
  · have t : (P₀ r).v≤C₀ r 1 := (mul_le_mul_iff_of_pos_left r₀).mp (by grind)
    grind
  have := duo (A:=1) i₁ i₃ (by grind) j₃;grind


end Route
#print axioms Route.bounds

end Position
