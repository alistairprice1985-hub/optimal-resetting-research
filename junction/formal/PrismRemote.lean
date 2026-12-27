import PrismCalm
import PrismResponse
import PrismAux
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : Bridge.C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → Bridge.C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {s' g' h' l' x' y' : Map R}
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

variable (w₃ : Panel w₁ w₂ K b c d e T T₁ T₂ U V s' g' h' l' x' y')
include w₃

variable (t₀ : Tables K c T T₁ T₂ P U V S₀ M₀ U₀ Y₀)
include t₀

open Witness RemoteArm
variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

theorem Panel.detector (hc : CompleteUnit R) (hk : 1≤K)
    (hr : 0<r) (w : 1≤K*r) (j : 2*(φ₁ r+φ₂ r)=3) (eq : Z^2=K*r)
    (hz : 1≤Z) (v : 0<a) (cut : 1024000*a^2=1) (gap : ¬Mode d (K⁻¹*(32*a^2)) w₁)
    (cost : Cash (a^2) E L B M p) (B₀ : B=giant R)
    (ha : (p:R)≤A) (ha₀ : 100≤A) (arm : ArmAt Y₀ (a^2)) (bound : X≤2^k)
    (probe : Probe Y₀ (order k p) (a^2) X)
    (quiet : Calm K a Z B S₀ M₀) (n : Nat) :
    ∃ f, RemoteArm.Remote m S₀ f K Z a A n k := by
  obtain ⟨b₀,hc₁,l,_⟩ := p₀.solution.1.lengths
  obtain ⟨f,h,positive,reg,sm,wide⟩ := quiet
  let W := operator (Witness.segment K S₀) M₀ (a^2)
  have stripe : Stripe f a Z (B*W) := by
    refine ⟨reg,fun z i l => le_trans (wide z i l) ?_⟩
    exact (show ∀ d : R,B*d*W≤B*W*d by intro; grind) _
  obtain ⟨g,y,s,t⟩ := w₃.correction t₀ p₀ hc hk hr w j eq hz v cut
  have stripe' : Stripe g a Z B := by rw [B₀]; exact ⟨s,t⟩
  obtain ⟨β,β₁,α₁,α₂,β₂,norm⟩ := weights positive hc₁
  have q : 0≤B := by have := cost.amount; grind
  have z := stripe.blend stripe' q β₁ α₁ β₂ α₂
  have a₀ := DiskProof.square v
  have bg := t₀.broad p₀ hc hk h sm β₁ β₂ q (order k p)
  have p' := w₃.localClose t₀ hc hk b₀ (by grind) hc₁ cut gap
  have aux : Aux K (β*c) β S₀ m U₀ Y₀ (a^2) B X M (order k p) :=
    ⟨arm,(p' _).2,(p' _).1,bg,by rw [t₀.rest hc hk p₀ β a₀]; exact norm,
      cut,⟨α₁,α₂⟩,β₁,cost.amount,cost.large.2,probe,
      t₀.path _,p₀.solution.2 _,t₀.turn _,t₀.arm _⟩
  refine ⟨_,⟨t₀.path n,?_⟩,E,L,X,M,B,β*c,β,100,p,U₀,Y₀,
    z.envelope cost hz v cut ha ha₀ n _,cost.half.2,aux,bound,
    cost.cap.1,cost.large.1,cost.cap.2,fun _ i => t₀.blend p₀ hc hk h y β i⟩
  intro x hx
  rw [t₀.path0 x hx]
  have d := ((p₀.path.sin hc p₀.path.density).signs _ (le_of_lt hx)).1
  change (1:R)^1≤(T x).S.v at d
  grind

#print axioms Panel.detector

end Prism
