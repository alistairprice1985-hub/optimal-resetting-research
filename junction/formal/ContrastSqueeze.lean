import ContrastTrend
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

variable {I J Z₀:Nat → R}
theorem limPower (v:Lim F 1) (n:Nat) : Lim (fun i=>(F i)^n) 1 := by
  induction n with
  | zero => simpa only [Semiring.pow_zero] using Lim.const (1:R)
  | succ n ih => exact (ih.mul v).congr (by intro i;rw [Semiring.pow_succ]) (by grind)

theorem limPacket {A₀ B₀:Nat → R → R} (p:∀i,Packet (U i) n (A₀ i) (B₀ i))
    (k:Lim U 1) (s:∀ Z₀:Nat → R, Lim Z₀ z → Lim (fun i=>B₀ i (Z₀ i)) a)
    (zp:0<z) : Lim (fun i=>A₀ i (z^2)) a := by
  have j := s _ ((k.mul (Lim.const z)).congr (fun i=>show _=U i*z from rfl) (by grind))
  apply squeezeLim (s _ (Lim.const z)) (((limPower k n).mul j).congr (fun i=>rfl) (by grind))
  exact Late.all (fun i=>((p i).bound z zp).2)

theorem convergence (hc:CompleteUnit R) (e:Switch.BM.Exponential E)
    {A₀:Nat → R → R} (q:∀i,Build E (U i) (I i) (J i) (F i) (G i) (A₀ i) (U₀ i) (V₁ i))
    (k:Lim U 1) (i:Lim I b) (j:Lim J c) (l:Lim F x) (h:Lim G y) (p:0<r)
    {a b':R} (n:∀ z,0<z → z^2=r → a=main E b c x y z)
    (d:∀ z,0<z → z^2=r → b'=bottom E x y z) :
    Lim (fun i=>U₀ i 0 r) a ∧ Lim (fun i=>V₁ i 0 r) b' := by
  obtain ⟨z,u,v⟩ := DiskProof.positiveRoot hc p
  rw [n z u v,d z u v,←v]
  exact ⟨limPacket (fun t=>(q t).n) k (fun _ s=>trendMain e i j l h s u) u,
    limPacket (fun t=>(q t).d) k (fun _ s=>(trendCos e l s).mul (trendCos e h s)) u⟩
end Contrast
