import HeightIdentify
import TailPair

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI YLow Moments Arbor
namespace Prism.Horizon.Height
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {p a b c d e x y z Z r t s w v A B K D H L M q u δ : R} {n i j k : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R} {τ : Nat → R}
variable {P S V W X Y : R → Jet R} {U₀ V₀ W₀ X₀ Y₀ : Jet R}

theorem cutoff (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (pc:0<b*c) (xd : 0<d) (xe : 0<e)
    (ml : I w₁ d+c*I w₂ e≤M)
    (bal : 64*e*M≤b*c*I w₁ d) (bal' : 64*d*M≤b*c*I w₂ e)
    (roots : Roots (Stationary (g.meanTable hc)) n t τ)
    (hp₀ : 0<r) (edge : ∀i,i<n → r≤τ i)
    (lev : 0≤g.meanTable hc 1 r)
    (low : g.meanTable hc 0 r≤I (I w₀) 1+M) :
    b*c*(n:R)^4≤10^25*(M*d*e) := by
  obtain ⟨metric⟩ := Bridge.metric hc
  letI : Bridge.Euclidean R := metric
  let u : Short.RI.Segment w₁ d K:=⟨hc,xd,g.floor.2.1,g.ceiling.2.1⟩
  let w : Short.RI.Segment w₂ e K:=⟨hc,xe,g.floor.2.2,g.ceiling.2.2⟩
  have m₁ : 0<I w₁ d :=u.massPositive
  have m₂ : 0<I w₂ e :=w.massPositive
  have y := mul_pos g.lengths.2.1 m₂
  have mp : 0<M := by grind
  have cost := mul_pos (mul_pos mp xd) xe
  by_cases hn : n=0
  · rw [hn,Semiring.natCast_zero]
    grind
  have hp : 0<8*M*d*e := by grind
  have p:=pc
  let s := b*c*(8*M*d*e)⁻¹
  have sp : 0<s := mul_pos p (inv_pos_iff.mpr hp)
  have scale : 8*s*M*d*e=b*c := by
    have a : s*(8*M*d*e)=b*c := by
      unfold s
      rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
    grind
  have canon := JunctionLink.canonical hc g
  have sol := fun r hr => (canon.spatial r hr _).mpr rfl
  obtain ⟨x,y,hx,hy,i,j,f⟩:=Fixed.floorMean hc g u w sp (sol s (le_of_lt sp))
  rw [canon.positive _ sp] at f
  have pay := fixedPricePoint g.lengths.2.1 xd xe sp m₁ m₂ ml scale bal bal' i j
    (le_of_lt hx) (le_of_lt hy)
    (show s*(b*c)*x*y≤g.meanTable hc 0 s-I (I w₀) 1 by have := mul_pos g.lengths.2.1 hy;grind)
  have sh : s<r := by
    by_cases v : r≤s
    · have q := rise hc g xd xe ml bal bal' scale hp₀ v low
      grind
    grind
  obtain ⟨_,_,_,_,_,_,_,_,_,model⟩ := build hc (g.solved hc)
  have hk := g.bound
  obtain ⟨l,Z,_,G,hr,_,eq,ze,hz,ub,_,v,list⟩ := choose hc hk model roots
  have hR := le_trans (edge 0 (by omega)) (list.range 0 (by omega)).2
  apply pairAfterDrop hc hk model hr eq (by grind) ze ub v sp sh hR scale
    (le_of_lt cost) list edge
  · rw [(model.fixedBasal hc).1]
    grind
  rw [(model.fixedBasal hc).1]
  grind

#print axioms cutoff

end Prism.Horizon.Height
