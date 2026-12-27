import FixedShort
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

variable {w₀ w₁ w₂ H₁ H₂ : R → R} {σ : Density 1 w₀}
variable {L₁ L₂ K₀ κ η : R}
variable {G₀ : Join.Grid E₀ n z d s L ε}

/-- Use the true path factors in the physical-to-optical length comparison. -/
theorem scaledRoom (xp : 0<X) (lx : w*X≤first rev L₁ L₂) (le : v*E≤last rev L₁ L₂)
    (xe : X≤E) (ee : e₀≤E) (link : X*q=E) (eq : 2*q*g=1) (gp : 0<g)
    (vp : 0<v) (au : a≤2) (k₁ : 0<κ₁) (k₂ : 0<κ₂)
    (r₁ : w*g*κ₁=1) (r₂ : v*a*κ₂=1) (small : 128*u≤e₀) :
    e₀≤128*(κ₁*first rev L₁ L₂-u) ∧ e₀≤128*(κ₂*last rev L₁ L₂-u) := by
  have h := mul_le_mul_of_nonneg_left lx (le_of_lt k₁)
  have i := mul_le_mul_of_nonneg_left le (le_of_lt k₂)
  have f : w*κ₁=2*q := by
    apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_left gp).mp <;> grind
  have j : v*E*κ₂*a = E := by grind
  have k := mul_le_mul_of_nonneg_left au (le_of_lt (mul_pos (mul_pos vp (lt_of_lt_of_le xp xe)) k₂))
  have t : κ₁*(w*X)=2*E := by
    rw [←link]
    grind
  grind

open ShortCost

/-- Allocate the two optical scales without paying a power of either physical
    length beyond the product X times E squared. -/
theorem rescaledFrame (exp : Switch.BM.Exponential E₀)
    (bp : 0<b) (cp : 0<c) (unit : b+c=1) (rev : Bool)
    (xp : 0<X) (x1 : X≤1) (lx : first rev b (b*c)*X≤first rev L₁ L₂) (le : last rev b (b*c)*E≤last rev L₁ L₂)
    (xe : X≤E) (ex : E^2≤X) (dim : 2≤n)
    (cost : 10^120*(n:R)^4≤K*(b*c)^2*X*E^2) :
    Frame E₀ rev n b c L₁ L₂ K := by
  have hn : (1:R)^3≤(n:R) := by
    obtain ⟨j,r⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
    rw [Semiring.one_pow,r,Semiring.natCast_succ]
    have := cast_nn (R:=R) j
    grind
  have ep := lt_of_lt_of_le xp xe
  have eu : E≤1 := by
    have := sq_nonneg (a:=E-1)
    grind
  have bc := mul_pos bp cp
  obtain ⟨q,g,a,qp,link,cap,eq,gp,gu,sum,ap,au⟩ := weights xp xe ex
  obtain ⟨⟨l,u⟩,v,w⟩ := branchBounds bp cp unit rev
  obtain ⟨κ₁,p₁,r₁,i₁,j₁⟩ := active (lt_of_lt_of_le bc l) u gp eq l
  obtain ⟨κ₂,p₂,r₂,i₂,j₂⟩ := passive (lt_of_lt_of_le bc v) w ap au v
  obtain ⟨s₀,D,d₀,t,h,B₀,f⟩ := Growth.make dim (le_refl _) hn
  obtain ⟨e₀,p₀,r₀⟩ := ShortCost.solve ((10:R)^14) E (by grind) ep
  have ee : e₀≤E := by grind
  have e1 := le_trans ee eu
  obtain ⟨s,sp,wid⟩ := ShortCost.solve ((10:R)^6) e₀ (by grind) p₀
  obtain ⟨B,pB,eqB⟩ := ShortCost.solve (e₀^2) B₀ (power_pos p₀ 2) f.bp
  have bal : B*e₀^2=B₀ := by grind
  obtain ⟨size,base,span⟩ := ShortCost.depth f r₀ bal pB p₀ e1 wid
  obtain ⟨floor,small⟩ := ShortCost.width exp wid e1 sp base
  obtain ⟨left,right⟩ := scaledRoom xp lx le xe ee link eq gp (lt_of_lt_of_le bc v) au p₁ p₂ r₁ r₂ small
  have pay := price xp ep bc r₀ link p₁ p₂ j₁ j₂ cap size cost
  obtain ⟨L,large,limit,cutoff⟩ :=
    largeEnough bp (lt_of_lt_of_le zero_lt_one ap) gp (mul_pos p₀ f.dp) B n
  have ready : Setup rev n a g e₀ 1 s₀ D d₀ t h B₀ (e₀*d₀) s B L b :=
    ⟨f,p₀,e1,rfl,bal,span,sum,gp,by grind,.inr ⟨rfl,by grind,gu⟩,bp,large,limit,cutoff⟩
  exact ⟨a,g,e₀,1,s₀,D,d₀,t,h,B₀,e₀*d₀,s,B,L,κ₁,κ₂,q,ready,qp,by grind,
    r₁,r₂,by grind,i₂,floor,.inl small,left,right,pay⟩

#print axioms rescaledFrame

end Optical.Taper.Fixed
