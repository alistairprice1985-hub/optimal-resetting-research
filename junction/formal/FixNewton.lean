import FixBook
import FixCost
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ U V : Nat → R}
variable {Ω : (Nat → R) → Prop} {φ ψ : (Nat → R) → R → R} {W : (Nat → R) → R}
open Brouwer (Scalar ContinuousOn Supported Near)


/-- Continuous Newton coefficients even with repeated nodes. The budget W
may depend on the parameter with no continuity assumption on W. -/
theorem newtonFamily (room : Room S δ) (nodes : Nodes S δ τ n)
    (p : 0≤E) (ct : Pointwise m Ω S φ) (bound : ∀ U, Ω U → W U≤E)
    (bk : ∀ U, Ω U → Book S δ (n+1) (φ U) (W U)) :
    ∃ (P : (Nat → R) → Nat → R) (ρ : (Nat → R) → R → R),
      (∀ i, Scalar m Ω (fun U => P U i)) ∧ Pointwise m Ω S ρ ∧
      ∀ U, Ω U → stop n (P U) ∧ cost (P U) n≤growth δ n*W U ∧
        Book S δ 1 (ρ U) (W U) ∧
        ∀ y, S y → φ U y=read (P U) n y+chain τ n y*ρ U y := by
  induction n generalizing τ φ W with
  | zero =>
    refine ⟨fun _ _ => 0,φ,fun _ => Scalar.const _,ct,?_⟩
    intro U h
    refine ⟨fun _ _ => rfl,?_,bk U h,?_⟩
    · have := (bk U h).nn
      rw [cost,growth,Semiring.natCast_zero]; grind
    intro y _; rw [readZero,chain]; grind
  | succ n ih =>
    obtain ⟨hx,l⟩ := nodes.head
    obtain ⟨ψ,t,e,g⟩ := peelFamily room ct hx l p bound bk
    let V := fun U => W U-norm (φ U (τ 0))
    have less (U) (h : Ω U) : V U≤W U := by have := normNN (φ U (τ 0)); unfold V; grind
    obtain ⟨P,ρ,a,b,r⟩ := ih nodes.tail t (W:=V) (fun U h => le_trans (less U h) (bound U h)) g
    let Q := fun U => cons (φ U (τ 0)) (τ 0) (P U)
    refine ⟨Q,ρ,?_,b,?_⟩
    · intro i
      have s := (Scalar.const (n:=m) (A:=Ω) (-τ 0)).mul (a i)
      cases i with
      | zero => exact (ct (τ 0) hx).add s
      | succ i => exact (a i).add s
    intro U h
    obtain ⟨u,v,w,i⟩ := r U h
    refine ⟨consStop u _ _,boundCons u nodes ((bk U h).val hx) v,w.mono (less U h),?_⟩
    intro y hy
    unfold Q; rw [consRead u,chain,e U h y hy,i y hy]; grind (ematch := 0)

#print axioms newtonFamily
end Optical.Taper
