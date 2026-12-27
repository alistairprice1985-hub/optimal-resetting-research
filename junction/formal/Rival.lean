import RivalBudget
import RivalArm
import JunctionLinkZero
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism.JunctionLink
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r t s u v A B K D L M X Y α β : R}
variable {F G f g ρ w w₀ w₁ w₂ : R → R}

/-- At inverse short-arm mass scale the physical mean is bounded
    independently of the length of the other reflecting arm. -/
theorem rivalAt (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (unit : ∀ x,Inside 1 x → w₀ x=1)
    (arm : d≤L ∨ e≤L) (short : L≤1) (large : 1≤K*L)
    (hr : 0<r) (eq : r*(K*L)=1) :
    (physicalMean g hc r)^2≤2048*K^2*L := by
  have k : 0<K := by have := g.bound;grind
  have lp : 0<L := (mul_lt_mul_iff_of_pos_left k).mp (by grind)
  have rr := le_of_lt hr
  have h := canonical hc g
  have mn := h.grows _ rr
  have m : 0≤r*physicalMean g hc r :=
    mul_nonneg rr (show 0≤physicalMean g hc r by grind)
  have t := (h.spatial _ rr _).mpr rfl
  have tr := Tree.map t (s:=1) (q:=r) (e:=0) (by grind)
  rw [show 1+r*0=1 by grind] at tr
  obtain ⟨F,f,G,j,p,q,a₀,i,o,v,w⟩ := tr
  obtain ⟨hb,hl,u,l₁,l₂⟩ := g.lengths
  obtain ⟨α,x,a₁,a₂,a₃⟩:=Rival.arm hc l₁ g.floor.2.1 g.ceiling.2.1 k hr v
  obtain ⟨β,y,b₁,b₂,b₃⟩:=Rival.arm hc l₂ g.floor.2.2 g.ceiling.2.2 k hr w
  have cost := Rival.charge a₁ a₂ a₃ b₁ b₂ b₃ arm lp short (mul_pos hr k) eq
  have z : r≤1 := by have := mul_le_mul_of_nonneg_left large rr;grind
  have h₁ := Rival.path hc (homogeneousEdge p) hb (by grind) rr z
    (fun t a=>unit t ⟨a.1,by have := a.2;grind⟩)
  rw [a₀,x,Semiring.mul_one,show (1:R)^2=1 by grind] at h₁
  have h₂ := Rival.path hc (homogeneousEdge q) (le_of_lt hl) (by grind) rr z
    (fun t a=>unit (b+t) (by obtain ⟨_,_⟩:=a;constructor <;>grind))
  rw [o] at h₂
  exact Rival.drop lp m eq (Rival.combine h₁ i y h₂) cost

theorem rival (hc : CompleteUnit R) (g : Medium (fun _ => 1) w₁ w₂ b c d e K)
    (arm : d≤L ∨ e≤L) (short : L≤1) (large : 1≤K*L) :
    ∃ r : R, 0<r ∧ r*(K*L)=1 ∧ (physicalMean g hc r)^2≤10^12*K^2*L := by
  have h := inv_pos_iff.mpr (show 0<K*L by grind)
  have eq := Field.inv_mul_cancel (show K*L≠0 by grind)
  have i := rivalAt hc g (fun _ _=>rfl) arm short large h eq
  have j := mul_nonneg (show 0≤K by have := g.bound;grind) (show 0≤K*L by grind)
  exact ⟨_,h,eq,by grind⟩

#print axioms rivalAt
#print axioms rival
end Prism.JunctionLink
