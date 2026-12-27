import ArborFactor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {m : Matrix R}

theorem Hom.floor (p : Hom L s ρ F f) (hc : CompleteUnit R)
    (h : Density L ρ) (l : 0<L) (hs : 0<s) (u : 0≤F 0) (v : 0≤F L) :
    F 0+L*f 0≤F L := by
  have t : Edge L F f := by
    refine ⟨le_of_lt l,p.value,_,s,p.deriv,hs,?_⟩
    intro x i y
    have := mul_nonneg (mul_nonneg (le_of_lt hs)
      (show 0≤ρ x-1 by have := h.floor _ i; grind)) (show 0≤ -F x by grind)
    grind
  have e := (t.start hc (fun _ => by grind)).2 u
  have k := down p.value hc (le_refl _) (le_of_lt l) (le_refl _) (a:=f 0) (by
    intro x a b
    have y := down p.deriv hc (le_refl _) a b (a:=0) (fun z c d => by
      have i : Inside L z := ⟨c,le_trans d b⟩
      exact mul_nonneg (mul_nonneg (le_of_lt hs) (le_trans zero_le_one (h.floor _ i))) (e _ i))
    grind)
  grind

theorem Basis.positive (p : Basis L s ρ m) (hc : CompleteUnit R)
    (h : Density L ρ) (l : 0<L) (hs : 0<s) : 0<m.C ∧ 0<m.S := by
  obtain ⟨C,E,t,j,k,u,v⟩ := p.first
  obtain ⟨S,D,a,b,c,d,e⟩ := p.second
  have t1 := t.floor hc h l hs (by rw [j]; exact zero_le_one) (by rw [u]; exact p.signs.1)
  have t2 := a.floor hc h l hs (by rw [b]; exact le_refl _) (by rw [d]; exact p.signs.2.1)
  rw [j,k,u] at t1
  rw [b,c,d] at t2
  grind

theorem Basis.shoot (p : Basis L s ρ m) (hc : CompleteUnit R) (a b : R) :
    ∃ F f, Hom L s ρ F f ∧ F 0=a ∧ f 0=b ∧ F L=a*m.C+b*m.S ∧ f L=a*m.E+b*m.D := by
  obtain ⟨C,E,t,j,k,u,v⟩ := p.first
  obtain ⟨S,D,y,q,z,d,e⟩ := p.second
  have h := (t.deriv.scale hc a).plus (y.deriv.scale hc b) hc
  rw [show (fun x => a*(s*ρ x*C x)+b*(s*ρ x*S x))=
      (fun x => s*ρ x*(a*C x+b*S x)) by funext x; grind] at h
  exact ⟨_,_,⟨(t.value.scale hc a).plus (y.value.scale hc b) hc,h⟩,by grind,by grind,
    by rw [u,d],by rw [v,e]⟩

theorem Basis.det (p : Basis L s ρ m) (hc : CompleteUnit R) :
    m.C*m.D-m.S*m.E=1 := by
  obtain ⟨C,E,t,j,k,u,v⟩ := p.first
  obtain ⟨S,D,y,q,z,d,e⟩ := p.second
  have := t.wronskian y hc p.len
  grind

#print axioms Basis.shoot

end Arbor
