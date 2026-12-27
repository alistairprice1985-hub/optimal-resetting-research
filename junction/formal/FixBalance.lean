import FixNewton
import FixEdge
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


theorem balanceDeck (hc : CompleteUnit R) (room : Room S δ) (nodes : Nodes S δ τ n)
    (dim : n≤m) (pos : 0<B) (base : Deck m A p) (spare : A+4*e≤B) (nn : 0≤e)
    (ct : Pointwise m (Deck m B) S φ)
    (bk : ∀ U, Deck m B U → Book S δ (n+1) (φ U) e) :
    ∃ U, Deck m B U ∧ stop n (fun i => U i+p i) ∧
      cost (fun i => U i+p i) m≤2*e ∧
      (∀ y, norm y≤1 → norm (read (fun i => U i+p i) m y)≤2*e) ∧
      ∃ ρ : R → R, Book S δ 1 ρ e ∧ ∀ y, S y →
        φ U y+read (fun i => U i+p i) m y=chain τ n y*ρ y := by
  obtain ⟨P,ρ,c,_,s⟩ := newtonFamily room nodes nn ct (W:=fun _ => e) (fun _ _ => le_refl _) bk
  let G := fun U i => -(p i+P U i)
  have a (U) (h : Deck m B U) : cost (P U) n≤2*e :=
    le_trans (s U h).2.1 (mul_le_mul_of_nonneg_right (growth_le nodes) nn)
  have gc : ContinuousOn m (Deck m B) G :=
    Brouwer.ContinuousOn.of_coord (fun i _ => ((Scalar.const (p i)).add (c i)).neg)
  have g (U) (h : Deck m B U) : Deck m B (G U) := by
    have q := (s U h).1
    refine ⟨?_,base.2.offset q (by have := a U h; grind (ematch := 0))⟩
    intro i j
    unfold G; rw [base.1 i j,q i (by omega)]; grind (ematch := 0)
  obtain ⟨U,u,w⟩ := deck_fixed hc pos gc g
  obtain ⟨q,_,b,r⟩ := s U u
  have eq : (fun i => U i+p i)=(fun i => -(P U i)) := by
    funext i
    have v := congrFun w i
    change -(p i+P U i)=U i at v
    grind (ematch := 0)
  have t : stop n (fun i => U i+p i) := by
    rw [eq]; intro i j; change -(P U i)=0; rw [q i j]; grind (ematch := 0)
  have l : cost (fun i => U i+p i) m≤2*e := by
    rw [costPadded t dim,eq,costNegative]; exact a U u
  refine ⟨U,u,t,l,fun _ v => le_trans (normRead _ _ v) l,ρ U,b,?_⟩
  intro y z
  rw [readPadded t dim,eq,
    show (fun i => -(P U i))=(fun i => (-1:R)*P U i) by funext i; grind (ematch := 0),
    readScale,r y z]; grind (ematch := 0)

theorem Nodes.room (nodes : Nodes S δ τ n) (hn : 2≤n)
    (s : ∀ x, 4*norm x≤1 → S x) : Room S δ := by
  apply quarter_room _ s
  have h : 2≤(n:R) := by
    have t : ((2:Nat):R)≤(n:R) := by
      clear nodes
      induction hn with
      | refl => exact le_refl _
      | step _ ih => rw [Semiring.natCast_succ]; grind
    rw [show ((2:Nat):R)=(2:R) by grind] at t; exact t
  have := mul_le_mul_of_nonneg_left h nodes.left; have := nodes.small; grind

/-- Coefficient compensation in the 2n-dimensional edge domain. -/
theorem balance (hc : CompleteUnit R) (hn : 2≤n)
    (s : ∀ x, 4*norm x≤1 → S x) (nodes : Nodes S δ τ n)
    (zp : 0<z) (base : Deck (2*n) (32*z) p) (small : e≤z)
    (ct : Pointwise (2*n) (Deck (2*n) (64*z)) S φ)
    (bk : ∀ U, Deck (2*n) (64*z) U → Book S δ (n+1) (φ U) e) :
    ∃ U, Deck (2*n) (64*z) U ∧ stop n (fun i => U i+p i) ∧
      cost (fun i => U i+p i) (2*n)≤2*e ∧
      (∀ y, norm y≤1 → norm (read (fun i => U i+p i) (2*n) y)≤2*e) ∧
      ∃ ρ : R → R, Book S δ 1 ρ e ∧ ∀ y, S y →
        φ U y+read (fun i => U i+p i) (2*n) y=chain τ n y*ρ y := by
  have bd : Deck (2*n) (64*z) p := ⟨base.1,base.2.loose (by grind)⟩
  exact balanceDeck hc (nodes.room hn s) nodes (by omega) (by grind) base
    (by grind) (bk p bd).nn ct bk

#print axioms balance
end Optical.Taper
