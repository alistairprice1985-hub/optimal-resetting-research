import PrismReaction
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

variable {J₀ G₀ D₀ F₀ C₀ Y₁ : Table R}
open Witness

variable (w₃ : Panel w₁ w₂ K b c d e T T₁ T₂ U V s' g' h' l' x' y')
include w₃

variable (t₀ : Tables K c T T₁ T₂ P U V S₀ M₀ U₀ Y₀)
include t₀

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

theorem Panel.hear (hc : CompleteUnit R) (hk : 1≤K)
    (hr : 0<r) (w : 1≤K*r) (j : 2*(φ₁ r+φ₂ r)=3) (eq : Z^2=K*r)
    (hz : 1≤Z) (v : 0<a) (cut : 1024000*a^2=1)
    (cost : Cash (a^2) E L B (2^8192) p) (B₀ : B=giant R)
    (ha : (p:R)≤A) (ha₀ : 12800≤A) (hd : 1≤D) (eh : (k:R)≤A*D)
    (arm : ArmAt Y₀ (a^2)) (bound : X≤2^k)
    (probe : ∀ i,Probe Y₀ i (a^2) X)
    (l : 2^tinyOrder (order k p)*c≤1)
    (quiet : Split K a Z B U (Witness.segment K S₀) M₀ D₀) (n : Nat) :
    ∃ f d,Bridge.Detection f Z a (A^2*D) n ∧ 0<d ∧
      ∀ x,0<x → real d*f (real (K*x))=real (operator S₀ m x) := by
  obtain ⟨_,hc₁,_,_⟩ := p₀.solution.1.lengths
  obtain ⟨f,h,reg,wide⟩ := quiet.outer
  let W := operator (Witness.segment K S₀) M₀ (a^2)
  have stripe : Stripe f a Z (B*W) := by
    refine ⟨reg,fun z i l => le_trans (wide z i l) ?_⟩
    exact (show ∀ d : R,B*d*W≤B*W*d by intro; grind) _
  obtain ⟨g,y,s,t⟩ := w₃.correction t₀ p₀ hc hk hr w j eq hz v cut
  have stripe' : Stripe g a Z B := by rw [B₀]; exact ⟨s,t⟩
  obtain ⟨β,β₁,α₁,α₂,β₂,norm⟩ := weights quiet.nn hc₁
  have q : 131072≤B := by rw [B₀]; exact enormous R
  have z := stripe.blend stripe' (by grind) β₁ α₁ β₂ α₂
  have a₀ := DiskProof.square v
  have e := z.envelope cost hz v cut ha (by grind) n (order k p)
  have t₁ := centerLower v e.scale.2.2 hz t (y _ a₀)
  have o := orderSide bound cost.cap.1 cost.cap.2 (probe 0).positive (by grind)
    cost.large.1 (show a^2≤1 by grind)
  have loud := w₃.loud t₀ p₀ hc hk cut quiet q (by unfold order; omega) l β₁ α₁ α₂
    β₂ norm t₁ arm probe o cost.half.2
  have g₀ := fun x hx => t₀.blend p₀ hc hk h y β (x:=x) hx
  have b := signalLadder (N:=order k p+1) hk β (t₀.path _) (p₀.solution.2 _)
  have coeff := realCoefficients hc a₀ b (fun x i => by rw [g₀ _ i,realRe]) e.center
  have det := e.detection ha₀ hd eh (coeff.anchor hc a₀ e.smooth cost.half.1 cost.envelope.2 loud)
  exact ⟨_,_,det,mul_pos (Moments.power_pos (by grind : 0<K) 3) (inv_pos_iff.mpr β₁),
    secondAxis (by grind) β₁ g₀⟩

#print axioms Panel.hear

end Prism
