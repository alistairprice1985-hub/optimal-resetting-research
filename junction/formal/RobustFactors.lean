import RobustPrice
import RobustPath
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Robust
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}


theorem unitDensity : Density (1:R) (fun _ => 1) := ⟨regularC _,fun _ _ => le_refl _⟩

structure Route (hc : CompleteUnit R) (b c : R) (C S X Y : R → R → R)
    (P T V W : R → Jet R) : Prop where
  first : 0<b
  middle : b≤c
  last : 0<c
  unit : b+c=1
  path : Path b c (kernel hc unitDensity) (kernel hc (regSuffix unitDensity (le_of_lt first) unit))
    C S X Y
  match₀ : Matches b c C S Y P T V W

theorem route (hc : CompleteUnit R) (a : 0<b) (m : b≤c) (l : b+c=1) :
    ∃ C S X Y P T V W, Route hc b c C S X Y P T V W := by
  have j := lt_of_lt_of_le a m
  obtain ⟨C,S,X,Y,P,T,V,W,p,z⟩ := regPath hc unitDensity (le_of_lt a) j l
  exact ⟨C,S,X,Y,P,T,V,W,a,m,j,l,p,z⟩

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
  refine ⟨y,p.middle,i,l,?_,by rw [←s];exact u,by rw [v];exact a,?_,?_⟩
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

theorem ceiling :
    ∃ C:R, 0<C ∧ ∀ r:R, 0≤r → r≤1 →
      (T₀ r).v≤C ∧ (V₀ r).v≤C ∧ (W₀ r).v≤C := by
  have m := p.match₀.factors
  have j := (m.s.diff.add m.v.diff).add m.w.diff
  obtain ⟨t,l,u,v⟩ := ((Short.D.const 0).sub j).minimum hc (le_refl 0) zero_lt_one
  have a := m.s.signs _ l
  have h := m.v.signs _ l
  have y := m.w.signs _ l
  refine ⟨1+(T₀ t).v+(V₀ t).v+(W₀ t).v,by grind,?_⟩
  intro r k f₀
  have := v r k f₀
  have := m.s.signs _ k;have := m.v.signs _ k;have := m.w.signs _ k
  grind
end Route
#print axioms Route.bounds
#print axioms Route.ceiling
end Robust
