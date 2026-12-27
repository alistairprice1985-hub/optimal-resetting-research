import PrismPath
import PrismSlope
import PrismExist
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

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

theorem stretch (l : 1≤4*L) (r₀ : 288≤r) (i : L^3≤6*x) :
    3*L≤r*x := by
  have u : 0<L := by grind
  have a := mul_le_mul_of_nonneg_left l (le_of_lt u)
  have b := mul_le_mul_of_nonneg_left a (le_of_lt u)
  have c := mul_le_mul_of_nonneg_right r₀ (show 0≤x by grind)
  grind

theorem Frame.sinPos (p : Frame L ρ T φ) (hc : CompleteUnit R) (l : 0<L) (hr : 0<r) :
    0<(T r).S.v := ((p.basis _ hr).positive hc p.density l hr).2

theorem Frame.large (p : Frame L ρ T φ) (hc : CompleteUnit R) (l : 1≤4*L) (r₀ : 288≤r) :
    3≤4*φ r := by
  have hr : 0<r := by grind
  let κ := kernel hc p.density
  let a := coeff κ.op (mono 1) L
  have h := p.sin hc p.density
  have w : (T r).S.v≤a 0+r*(T r).S.d := lowerSeries h hr (fun i =>
    nn (κ.op.poly 1) (powerNN L 1) i _ (endpoint p.length))
  have z : a 0+a 1*r≤(T r).S.v := h.val.two (le_of_lt hr)
  have t : 3*L≤r*a 1 := stretch l r₀ (s1 κ _ (endpoint p.length))
  have e : a 0=L := by change L^1=L; grind
  have q := p.scale _ hr
  apply (mul_le_mul_iff_of_pos_right (p.sinPos hc (by grind) hr)).mp
  grind

theorem part (v : Density L ρ) (q : b≤L) : Density b ρ :=
  ⟨v.variation.restrict q,fun _ h => v.floor _ ⟨h.1,le_trans h.2 q⟩⟩

theorem tail (v : Density L ρ) (l : 0≤b) (q : b+c=L) :
    Density c (fun t => ρ (b+t)) := by
  refine ⟨v.variation.translate l (by grind),?_⟩
  rintro t ⟨i,j⟩
  exact v.floor _ ⟨by grind,by grind⟩

theorem Frame.huge (p : Frame L ρ T φ) (hc : CompleteUnit R) (l : 1≤2*L) (r₀ : 288≤r) :
    3≤2*φ r := by
  let y := (2:R)⁻¹*L
  have e : y+y=L := by
    have := Field.mul_inv_cancel (a:=(2:R)) (by grind)
    unfold y; grind
  have o : 0≤y := by grind
  have hr : 0<r := by grind
  obtain ⟨U,f,u⟩ := make hc o (part p.density (by grind))
  obtain ⟨V,g,v⟩ := make hc o (tail p.density o e)
  have a := u.large hc (by grind) r₀
  have b := v.large hc (by grind) r₀
  have k := (High.path (le_of_lt hr) (u.valid hc hr) (v.valid hc hr)).sl.2
  rw [←(combine hc e u v p hr).2.2] at k
  rw [p.scale _ hr] at k
  have := (mul_le_mul_iff_of_pos_right (p.sinPos hc (by grind) hr)).mp k
  grind

end Prism
