import RobustNested
import RobustCount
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


/-- Realized list plus an explicit description of both reflecting profiles.
    The one-site fallback allows a zero rate. -/
def Realized (hc : CompleteUnit R) (b c X Y K q : R) (k : Nat) :=
  ∃ w f, Physical hc b c X Y K w f ∧ Selected k q f ∧
    ((k=1 ∧ w=fun _ => 1) ∨
      (Ridge k q f ∧ ∃ Z θ, Scales k b K q (1024*q) Z ∧ Brouwer.Box k θ ∧
        w=stack Z (1024*q) K k θ))

theorem obtainList (hc : CompleteUnit R) (bp : 0≤b) (sm : 2*b≤1)
    (unit : b+c=1) (left : 2*b≤X) (right : 2*b≤Y) (kp : 1≤K)
    (v : 2≤q) (l : 1≤k) (a : k=1 ∨ q^(26*k)≤K*b^2) :
    Realized hc b c X Y K q k := by
  rcases a with e₀|w₀
  · subst k
    obtain ⟨f,p,i⟩ := single hc bp (by grind : 0<c) unit (by grind : 0≤X)
      (by grind : 0≤Y) kp q
    exact ⟨_,f,p,i,.inl ⟨rfl,rfl⟩⟩
  have h : 0<b := by
    by_cases z : b=0
    · rw [z] at w₀
      have := power_pos (show 0<q by grind) (26*k);grind
    grind
  obtain ⟨Z,θ,f,i,t,p,d⟩ := nested hc h sm unit left right kp l v (le_trans (pay v k) w₀)
  exact ⟨_,f,p,d.selected,.inr ⟨d,Z,θ,i,t,rfl⟩⟩

/-- One may take L equal to min(1,X,Y). For every q at least two and
    for all nonnegative prescribed lengths the construction gives at least
    one minimizer, and k at least log(1+K L²)/(55 log q). -/
theorem large (hc : CompleteUnit R) (lo : 0≤L) (hi : L≤1)
    (left : L≤X) (right : L≤Y) (kp : 1≤K) (v : 2≤q) :
    ∃ b c, 2*b=L ∧ b+c=1 ∧ ∃ k:Nat,
      1≤k ∧ 1+K*L^2≤q^(55*k) ∧ Realized hc b c X Y K q k := by
  obtain ⟨b,g⟩ : ∃ b, 2*b=L := by
    refine ⟨(2:R)⁻¹*L,?_⟩
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  obtain ⟨k,l,j,i⟩ := cover hc v (K*b^2)
  have t := count v l j
  refine ⟨b,1-b,g,by grind,k,l,?_,obtainList hc (by grind) (by grind) (by grind)
    (by grind) (by grind) kp v l i⟩
  rw [←g];grind

/-- A numerical form requiring no logarithm interface. -/
theorem dyadic (hc : CompleteUnit R) (lo : 0≤L) (hi : L≤1)
    (left : L≤X) (right : L≤Y) (kp : 1≤K) (v : 2≤q) (d₀ : q^n≤1+K*L^2) :
    ∃ b c k, 1≤k ∧ n≤55*k ∧ Realized hc b c X Y K q k := by
  obtain ⟨b,c,_,_,k,l,j,i⟩ := large hc lo hi left right kp v
  exact ⟨b,c,k,l,pow_reflect (by grind : 1<q) (le_trans d₀ j),i⟩

#print axioms large
#print axioms dyadic
end Robust
