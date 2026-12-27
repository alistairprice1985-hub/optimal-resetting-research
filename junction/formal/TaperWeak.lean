import TaperVol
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

structure Shift (S : R → Prop) (δ : R) (n : Nat) (g : R → R) (a h : R) : Prop where
  nn : 0≤a
  cap : a≤2
  slope : Book S δ n g 6
  close : Book S δ n (fun y => g y-a) (8*h)

theorem From.weak (j : From S δ n f g B a) (s : Book S δ n f h) (t : 2*h≤1) :
    ∃ q,Book S δ n q 2 ∧ Book S δ n (fun y => q y-a) (2*h) ∧
      ∀ y,S y → g y=B*(1+f y*q y) := by
  obtain ⟨l,r,p,b,c⟩:=j
  have k:=s.mul b
  have w:Book S δ n (fun _ => a) 1 := Book.const (by rw [normPos l];exact r)
  refine ⟨_,(w.add k).mono (B:=2) (by grind),?_,c⟩
  exact (k.mono (show h*2≤2*h by grind)).congr (by intro y _;grind)

theorem From.pair (j : From S δ n f g B a) (k : From S δ n f G C b)
    (s : Book S δ n f h) (t : 2*h≤1) :
    ∃ q, Shift S δ n q (a+b) h ∧
      ∀ y,S y → g y*G y=B*C*(1+f y*q y) := by
  obtain ⟨u,p,c,i⟩:=j.weak s t
  obtain ⟨v,r,e,l⟩:=k.weak s t
  have w:=(s.mul (p.mul r))
  refine ⟨fun y => u y+v y+f y*(u y*v y),⟨plus0 j.noneg k.noneg,
    by have :=j.small;have :=k.small;grind,((p.add r).add w).mono (by grind),?_⟩,?_⟩
  · apply (((c.add e).add w).mono (B:=8*h) (by grind)).congr
    intro y _;grind
  intro y w
  rw [i y w,l y w]
  grind

theorem Book.shrink (h : Book S δ n f A) (_b : 0≤B) (k : A*D≤B) (p : 0≤D) :
    Book S δ n (fun y => D*f y) B := by
  have v:=h.scale D
  rw [normPos p] at v
  exact v.mono (by grind)

end Optical.Taper
