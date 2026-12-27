import LensMask
import OpticJoin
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

variable {S T A₀ H₁ H₂ : Map R} {w₁ w₂ : R → R} {L₁ L₂ : R}
  {P₀ T₀ V₀ W₀ : R → YLow.Jet R}

variable {κ : Kernel (1:R)} {σ : Kernel c} {C₀ S₀ X₀ Y₁ : R → R → R}
open Lattice Taper
variable {E : R → R} {e : R} {G₀ : Join.Grid E n e d s L δ}

theorem enoughCells (G : Join.Grid E n e d s L δ)
    (t : 120*(n:R)*d≤s) : 120*(n:R)≤(G.k:R)*G.h := by
  apply (mul_le_mul_iff_of_pos_right G.setup.dp).mp
  rw [Semiring.mul_assoc (G.k:R),G.span]
  exact t

/-- The finite, installed arms give an all-orders holomorphic correction
    on the closed interpolation disk, with its value identified on the real
    line in the normalized physical coordinates of both arms. -/
theorem disk (hc : CompleteUnit R) (i : 0<b)
    (h : Short.Vol.Path b c κ σ C₀ S₀ X₀ Y₁) (u : ∀ x,Inside 1 x → κ.w x≤1)
    (m₀ : Matches b c C₀ S₀ Y₁ P₀ T₀ V₀ W₀)
    (A₁ : Join.Family G₀ 1 X B K) (A₂ : Join.Family G₀ D Y B K)
    (cd : c*D=1) (db : 32*d≤1) (r₀ : 1≤B) (bs : 80≤B*d^2)
    (l : 2≤d*L) (v : δ*2^(120*n)≤1) (t : 120*(n:R)*d≤s)
    (q : Deck (2*n) (64*e) p) :
    ∃ F : Map R,
      (∀ u,4*mag u≤1 → (∀ j,Germ j F u) ∧ mag (F u)*2^(100*n)≤1) ∧
      (∀ y x r : R,4*mag (real y)≤1 → x*(d*(1-y))=1+y → B*r=x^2-1 → 0≤r →
        F (real y)=real (Taper.error y x (T₀ r).v (c⁻¹*(V₀ r).v) (b⁻¹*c⁻¹*(W₀ r).v)
          ((x-1)*(1+(1+y)*Taper.read p (2*n) y)) (A₁.Y p r) (c*A₂.Y (fun _ => 0) r))) := by
  have q₀ : Deck (2*n) (64*e) (fun _ => 0) := Deck.null (by have := G₀.zp;grind)
  have g := G₀.setup
  have b₀ := enoughCells G₀ t
  have a := masked g q G₀.zp G₀.d1 zero_le_one (le_refl _) (by grind : (1:R)*1=1)
    l r₀ G₀.kp (A₁.installed p q) (le_of_lt G₀.ep) v b₀
  have w := masked g q₀ G₀.zp G₀.d1 (le_of_lt h.last) (by have := h.length;grind) cd l r₀
    G₀.kp (A₂.installed _ q₀) (le_of_lt G₀.ep) v b₀
  have cost₀ := initialCost g.clock (covered q (le_of_lt g.dp) G₀.d1 G₀.hn G₀.zp)
  have tiny := G₀.tiny
  obtain ⟨F,q₁⟩ := report hc i h u m₀ g.dp db (by grind : 0<B) bs (dyadic (R:=R) n G₀.hn).2.1
    (A₁.solver p q) (A₂.solver _ q₀) a (w.vanish (nullMask d (2*n))) (by grind)
  have j := q₁.result G₀.hn
  refine ⟨F,fun u a => ⟨j.analytic _ a,j.bound _ a⟩,?_⟩
  intro y x r e₁ k f d₀
  rw [A₁.Yeq q,A₂.Yeq q₀,j.agree y x r e₁ k f d₀,directMask q.1 d k]
#print axioms disk
end Optical.Lens
