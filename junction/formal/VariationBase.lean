import Taylor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Variation
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z r s t u w q : R} {n k i j : Nat}
variable {a c b v l : Nat→R} {A C B f g h : R→R} {X Y Z E m : Nat→R→R}
structure Data (a c b v : Nat→R) (A C B f : R→R) : Prop where
  ea : Entire a
  ec : Entire c
  eb : Entire b
  bp : ∀ i,0<b i
  ra : Represents a A
  rc : Represents c C
  rb : Represents b B
  coeff : ∀ i,a i-c i=v i*b i
  ratio : ∀ x,0<x → A x-C x=f x*B x
  pattern : ∀ i,1≤i → v i≤v (i+1) → v (i+1)<v (i+2)

def repeated (a : Nat→R) : Nat→Nat→R
  | 0 => a
  | n+1 => delta (repeated a n)

theorem entire (p : Entire a) (n : Nat) : Entire (repeated a n) := by
  induction n with
  | zero => exact p
  | succ n ih => exact ih.derived

theorem iterate (p : ∀ i,0<b i) (n i : Nat) : 0<repeated b n i := by
  induction n generalizing i with
  | zero => exact p _
  | succ n ih => exact mul_pos (ih _) (cast_pos _)

theorem Data.expanded (o : Data a c b v A C B f) (n i : Nat) :
    repeated a n i-repeated c n i=v (n+i)*repeated b n i := by
  induction n generalizing i with
  | zero => simpa only [repeated,Nat.zero_add] using o.coeff i
  | succ n ih =>
    rw [repeated,repeated,repeated,delta,delta,delta,show n+1+i=n+(i+1) by omega]
    have := congrArg (fun t=>t*((i+1:Nat):R)) (ih (i+1))
    grind

theorem table (hc : CompleteUnit R) (p : Entire a) :
    ∃ X : Nat→R→R,∀ n, Represents (repeated a n) (X n) :=
  ⟨fun n=>Classical.choose ((entire p n).represent hc),
    fun n=>Classical.choose_spec ((entire p n).represent hc)⟩

structure Series (a c b : Nat→R) (X Y : Nat→R→R) : Prop where
  src : ∃ U V : Nat→R→R, (∀ n,Represents (repeated a n) (U n)) ∧
    (∀ n,Represents (repeated c n) (V n)) ∧ X=(fun n r=>U n r-V n r)
  den : ∀ n,Represents (repeated b n) (Y n)

theorem source (hc : CompleteUnit R) (o : Data a c b v A C B f) :
    ∃ X Y,Series a c b X Y := by
  obtain ⟨U,h⟩ := table hc o.ea
  obtain ⟨V,g⟩ := table hc o.ec
  obtain ⟨Y,j⟩ := table hc o.eb
  exact ⟨_,Y,⟨U,V,h,g,rfl⟩,j⟩

theorem Series.base (p : Series a c b X Y) (o : Data a c b v A C B f)
    (i : 0<x) : X 0 x=f x*Y 0 x := by
  obtain ⟨U,V,h,g,rfl⟩ := p.src
  have w {r s : R} {a : Nat→R} (h : High.Sum a r) (k : High.Sum a s) : r=s :=
    le_antisymm (h.2 _ k.1) (k.2 _ h.1)
  have j := le_of_lt i
  have u : U 0 x=A x := w (h 0 x j) (o.ra x j)
  have t : V 0 x=C x := w (g 0 x j) (o.rc x j)
  have z : Y 0 x=B x := w (p.den 0 x j) (o.rb x j)
  dsimp only
  rw [u,t,z,o.ratio _ i]

end Variation
