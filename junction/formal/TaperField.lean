import TaperWeak
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

/-- P is the offset path response. s,v,a are first divided differences of
    S, V/c and W/(bc), with the rate as argument. -/
structure FieldData (S : R → Prop) (δ : R) (n : Nat) (P s v a : R → R)
    (b α h : R) : Prop where
  bp : 0<b
  small : b≤1
  offset : Book S δ n P 2
  middle : Book S δ n s 2
  suffix : Book S δ n v 6
  cross : Shift S δ n a α h
  pos : 1≤12*α

open Short.Vol Short.Taylor
variable {J : Kernel (1:R)} {Jc : Kernel c}
variable {U V X₀ Y₀ : R → R → R}

theorem field (hc : CompleteUnit R) (h₀ : Book S δ n f h) (z : ∀ y,S y → 0≤f y)
    (v₀ : 2*h≤1) (q : Path b c J Jc U V X₀ Y₀) (p : 0<b)
    (w₀ : ∀ x,Inside (1:R) x → J.w x=1) :
    ∃ P s v a α,FieldData S δ n P s v a b α h ∧
      ∀ y,S y → U (f y) 1=1+f y*P y ∧ V (f y) 1=1+f y*s y ∧
        U (f y) b*Y₀ (f y) c=c*(1+f y*v y) ∧
        V (f y) b*Y₀ (f y) c=b*c*(1+f y*a y) := by
  have r := q.length
  have l := q.last
  have eb : Inside (1:R) b := ⟨le_of_lt p,by grind⟩
  have ec : Inside c c := ⟨le_of_lt l,le_refl _⟩
  have er : Inside (1:R) 1 := ⟨zero_le_one,le_refl _⟩
  have w (x : R) (u : Inside c x) : Jc.w x=1 :=
    (q.same x u).trans (w₀ _ ⟨plus0 (le_of_lt p) u.1,by have := u.2;grind⟩)
  obtain ⟨t,_,T⟩:=fromLeg hc h₀ z v₀ q.full.sin q.full.cos (q.full.sinLeg er)
    er zero_lt_one w₀ (le_refl _)
  obtain ⟨x,_,A⟩:=fromLeg hc h₀ z v₀ q.full.cos q.full.cos (q.full.cosLeg eb)
    eb zero_lt_one w₀ (le_refl _)
  obtain ⟨y,d,B⟩:=fromLeg hc h₀ z v₀ q.full.sin q.full.cos (q.full.sinLeg eb)
    eb p w₀ (le_refl _)
  obtain ⟨u,e,C⟩:=fromLeg hc h₀ z v₀ q.suffix.sin q.suffix.cos (q.suffix.sinLeg ec)
    ec l w (by grind)
  obtain ⟨P,i,j⟩:=splitSeries hc h₀ z v₀ (q.full.cos.entire er)
    (B:=1) (fun m => by
      have r:=unitCap w₀ (le_refl _) 0 m 1 er
      unfold mono at r;rw [Semiring.pow_zero] at r;exact r)
    (q.full.cos.represent hc q.full.cos er)
  obtain ⟨s,k,_,ks⟩:=T.weak h₀ v₀
  obtain ⟨v,hv,vs⟩:=A.pair C h₀ v₀
  obtain ⟨a,ha,as₁⟩:=B.pair C h₀ v₀
  rw [Semiring.mul_one] at i
  refine ⟨P,s,v,a,y+u,⟨p,eb.2,i,k,hv.slope,ha,?_⟩,?_⟩
  · have :=sq_nonneg (a:=b-c)
    have e₀ : 2*b^2+2*c^2=1+(b-c)^2 := by
      rw [show 2*b^2+2*c^2=(b+c)^2+(b-c)^2 by grind,r];grind
    have h₁ := le_trans (show 1≤1+(b-c)^2 by grind) (show 1+(b-c)^2≤2*b^2+2*c^2 by rw [e₀];exact le_refl _)
    grind (ematch := 0)
  intro Y w
  have j₁:=j Y w
  rw [cosInit] at j₁
  have j₂:=ks Y w
  have j₃:=vs Y w
  rw [Semiring.one_mul] at j₂ j₃
  exact ⟨j₁,j₂,j₃,as₁ Y w⟩

end Optical.Taper
