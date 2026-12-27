import ContrastBuild
import ClearEndpoint
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}
open Correct
variable {X₀ Y₀:Nat → R → R} {U₀ V₁:Nat → Nat → R → R}

theorem packetOne (a:Packet (1:R) n f g) (p:0<z) : f (z^2)=g z := by
  have t := (a.bound z p).2
  rw [Semiring.one_mul,Semiring.one_pow,Semiring.one_mul] at t
  exact le_antisymm t.2 t.1

theorem unit (l:0≤b) (h:0<c) (u:b+c=1) (i:0≤x) (j:0≤y) :
    Clear.UniformMedium b c x y 1 :=
  ⟨⟨⟨regularC _,fun _ _=>le_refl _⟩,⟨regularC _,fun _ _=>le_refl _⟩,
    ⟨regularC _,fun _ _=>le_refl _⟩⟩,⟨fun _ _=>le_refl _,fun _ _=>le_refl _,fun _ _=>le_refl _⟩,
    l,h,u,i,j⟩

theorem cosChain (hc:CompleteUnit R) (e:Switch.BM.Exponential E) (y:R) :
    ∃ A,Pure A ∧ ∀ z,0<z → A 0 (z^2)=cos E y z := by
  have a := Clear.expansion hc e y
  obtain ⟨f,r⟩ := a.entire.represent hc
  obtain ⟨X,p,q⟩ := Absolute.repr hc a.entire r
  refine ⟨X,p,?_⟩
  intro z l
  rw [q _ (by rw [Semiring.pow_two];exact mul_pos l l)]
  exact le_antisymm ((r _ sq_nonneg).2 _ (a.sum z l).1) ((a.sum z l).2 _ (r _ sq_nonneg).1)

theorem zeroSin (e:Switch.BM.Exponential E) (z:R) : sin E 0 z=0 := by
  unfold sin Clear.S
  rw [Semiring.mul_zero,show -(0:R)=0 by grind]
  grind

theorem zeroCos (e:Switch.BM.Exponential E) (z:R) : cos E 0 z=1 := by
  have v := Clear.twiceC E z 0
  rw [Semiring.mul_zero,show -(0:R)=0 by grind,e.zero] at v
  unfold cos;grind

structure Edge (E:R → R) (b c x y:R) (f:R → R) (X Y:Nat → R → R) : Prop where
  num : Pure X
  den : Pure Y
  n : ∀ z,0<z → X 0 (z^2)=main E b c x y z
  d : ∀ z,0<z → Y 0 (z^2)=bottom E x y z
  eq : ∀ r,0<r → X 0 r=f r*Y 0 r

theorem Edge.pos (a:Edge E b c x y f X₀ Y₀) (hc:CompleteUnit R) (e:Switch.BM.Exponential E)
    (r:R) (l:0≤r) : 0<Y₀ 0 r := by
  have h : 0≤Y₀ 0 r-1 := by
    apply ArmAbs.extendNonneg ((a.den.1 0).sub (D.const 1)) _ l
    intro t j
    obtain ⟨z,p,k⟩ := DiskProof.positiveRoot hc j
    rw [←k,a.d z p]
    have := bottomPos e z x y;grind
  grind

theorem edge (hc:CompleteUnit R) (e:Switch.BM.Exponential E)
    (l:0≤b) (h:0≤c) (u:b+c=1) (i:0≤x) (j:0≤y) :
    ∃ b' c' y', ∃ a:Clear.UniformMedium b' c' x y' 1, ∃ X Y,
      Edge E b c x y (a.meanTable hc 0) X Y := by
  by_cases cp:0<c
  · let a := unit l cp u i j
    obtain ⟨X,Y,q⟩ := build hc e a
    exact ⟨_,_,_,a,X,Y,q.num,q.den,fun z p=>packetOne q.n p,fun z p=>packetOne q.d p,q.eq⟩
  have c₀ : c=0 := by grind
  have b₀ : b=1 := by grind
  subst b c
  let a := unit (le_refl (0:R)) zero_lt_one (by grind) i (le_refl (0:R))
  obtain ⟨X,Y,q⟩ := build hc e a
  obtain ⟨A,p,k⟩ := cosChain hc e y
  refine ⟨_,_,_,a,_,_,q.num.prod p,q.den.prod p,?_,?_,?_⟩
  · intro z v
    change X 0 _*A 0 _=_
    rw [packetOne q.n v,k z v]
    unfold main
    rw [zeroSin e z,zeroCos e z];grind
  · intro z v
    change Y 0 _*A 0 _=_
    rw [packetOne q.d v,k z v]
    unfold bottom
    rw [zeroCos e z];grind
  intro r v
  change X 0 r*A 0 r=a.meanTable hc 0 r*(Y 0 r*A 0 r)
  rw [q.eq r v,Semiring.mul_assoc]
end Contrast
