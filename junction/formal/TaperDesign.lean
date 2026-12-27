import TaperTrace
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

theorem Trace.build (hk : 0<k) (l : ∀ y,S y → y≤1)
    (d : 4*δ*((2*k:Nat):R)≤1) (z : i+m=2*k)
    (a : Nodes S δ τ m) (h : Book S δ m f H) (v : Ledger δ i H B C) :
    Trace S δ τ (2*k) m f B C := by
  induction m generalizing i H B C f τ with
  | zero =>
    have := Nat.add_zero i
    rw [show i=2*k by omega] at v
    exact Trace.last hk l d h v
  | succ m ih =>
    have s : 4*δ*((i:R)+1)≤1 := by
      rw [←z,Semiring.natCast_add,Semiring.natCast_succ] at d
      have := mul_nonneg a.left (cast_nn (R:=R) m)
      grind
    obtain ⟨hx,j⟩:=a.head
    obtain ⟨g,e,r⟩:=h.2 _ hx j
    have p : 0<1-τ 0 := by have := normSides (τ 0);have := a.quarter;grind
    obtain ⟨u,u₁⟩:=splitBy p (B+f (τ 0))
    obtain ⟨w,w₁⟩:=splitBy p (C+u)
    obtain ⟨ν,c⟩:=v.step a.left s j (h.val hx) u₁ w₁
    exact Trace.push a u₁ w₁ e c (ih (i:=i+1) (by omega) a.tail r ν)

theorem design (hk : 0<k) (l : ∀ y,S y → y≤1)
    (a : Nodes S δ τ (2*k)) (h : Book S δ (2*k) f H) (s : 16*H≤1) :
    Trace S δ τ (2*k) (2*k) (fun y => 2+f y) 0 (-1) := by
  have j := a.small
  let m := 2*k-1
  have n : 2*k=m+1 := by unfold m;omega
  have q : Book S δ (2*k) (fun y => 2+f y) (2+H) :=
    (Book.const (by rw [normPos (by grind)];exact le_refl _)).add h
  rw [n] at a h q
  obtain ⟨hx,r⟩:=a.head
  obtain ⟨g,o,t⟩:=q.2 _ hx r
  have p : 0<1-τ 0 := by have := normSides (τ 0);have := a.quarter;grind
  obtain ⟨B,u⟩:=splitBy p (2+f (τ 0))
  obtain ⟨C,w⟩:=splitBy p (B-1)
  obtain ⟨v,c⟩ := Ledger.first a.left a.quarter r h.nn s (h.val hx)
    (H:=2+H-norm (2+f (τ 0))) rfl u w
  have y:=Trace.build hk l j (i:=1) (by omega) a.tail t v
  have e := Trace.push a (f:=fun y => 2+f y) (B:=0) (C:=-1)
    (u:=B) (v:=C) (by grind) (by grind) o c y
  rw [←n] at e
  exact e

#print axioms design

end Optical.Taper
