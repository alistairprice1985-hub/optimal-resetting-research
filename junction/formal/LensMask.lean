import LensDelta
import LensInstall
import TaperSize
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f g w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

open Lattice Taper
variable {E : R → R} {κ e : R} {js : List (Tile R)} {N₀ : Nat}

theorem vanishes (p₀ : stop m p) (d₀ : 0<d) :
    ∃ V : C R, V*(real 1+real d)=real d-real 1 ∧ valP (mask d p) (m+1) V=real 0 := by
  let y := (d-1)*(1+d)⁻¹
  have h : y*(1+d)=d-1 := by
    unfold y;rw [Semiring.mul_assoc,Field.inv_mul_cancel (show 1+d≠0 by grind)];grind
  refine ⟨real y,by apply Bridge.ext <;>simp <;>grind,?_⟩
  rw [maskAt p₀,show real (1-d)+real (1+d)*real y=real 0 by apply Bridge.ext <;>simp <;>grind]
  apply Bridge.ext <;>simp <;>grind

theorem directMask (p₀ : stop m p) (d : R) (e : x*(d*(1-y))=1+y) :
    direct (mask d p) (m+1) y x=(x-1)*(1+(1+y)*Taper.read p m y) := by
  unfold direct Taper.read
  rw [maskAt p₀]
  have := congrArg (fun t => t*(valP p m (real y)).re) e
  simp only [addRe,addIm,mulRe,mulIm,realRe,realIm]
  grind

theorem nullMask (d : R) (m : Nat) (u : C R) :
    valP (mask d (fun _ => 0)) (m+1) u=real 0 := by
  rw [maskAt (show stop m (fun _ => (0:R)) by intro _ _;rfl),
    Lattice.evalZero (fun _ => 0) (fun _ => rfl)]
  apply Bridge.ext <;>simp <;>grind

theorem masked (b : Ready E a h d κ L (2*(384*e*(n:R)^2)) δ (2*n+1) n N)
    (p₀ : Deck (2*n) (64*e) p) (g : 0<e) (w : d≤1)
    (o : 0≤c) (x : c≤1) (y : c*D=1) (l : 2≤d*L) (e₁ : 1≤B) (q : 0<k)
    (r : Installed (synth a (mask d p) (2*n+1)) N D (E (-2*(h*d))) t k B X K js)
    (e₀ : 0≤δ) (v : δ*2^(120*n)≤1) (long : 120*(n:R)≤(k:R)*h) :
    Accuracy B d X c (tolerance n) (profile B js) (mask d p) (2*n+1) := by
  obtain ⟨V,i,j⟩ := vanishes p₀.1 b.dp
  exact install b (covered p₀ (le_of_lt b.dp) w b.clock.npos g) o x y l e₁ q i j r e₀ v long
#print axioms masked
end Optical.Lens
