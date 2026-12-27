import OccLimit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys.Occ
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r a b c L K s e t x y m n q : R} {f g u v w h j : R → R}
variable {L₁ L₂ K₁ K₂ : R} {w₁ w₂ : R → R}
variable {bnd : R}
variable {F G U : Obs R}
variable {P : R → Obs R → R} {B : R}

theorem expected (hc : CompleteUnit R) (hb : 0 ≤ b) (lc : 0 ≤ c)
    (l₁ : 0 ≤ L₁) (l₂ : 0 ≤ L₂)
    (law : Law w w₁ w₂ b c L₁ L₂ r P) (h : Mean w w₁ w₂ b c L₁ L₂ r m) :
    Expected P m := by
  obtain ⟨F,U,i,start,stop⟩ := test h
  obtain ⟨B,bp,ub⟩ := domainBound hc i hb lc l₁ l₂
  constructor
  · intro t y q
    by_cases e : m < y
    · obtain ⟨T,v,l,k,_,z⟩ :=
        approach law i start stop lc bp ub q.nn (show 0 < y-m by grind)
      have a : Vol.Lower (survival P) T (y+(T-t)*0) :=
        Vol.Lower.step q l (fun x u _ => law.pos x (le_trans q.nn u))
      have := k.1 _ a
      grind
    grind
  intro v bd
  by_cases e : v < m
  · obtain ⟨t,u,_,p,z,_⟩ :=
      approach law i start stop lc bp ub (le_refl 0) (show 0 < m-v by grind)
    have := p.2 v (bd t)
    grind
  grind

theorem identification (hc : CompleteUnit R) (hb : 0 ≤ b) (lc : 0 ≤ c)
    (l₁ : 0 ≤ L₁) (l₂ : 0 ≤ L₂)
    (law : Law w w₁ w₂ b c L₁ L₂ r P) (h : Mean w w₁ w₂ b c L₁ L₂ r m) :
    Expected P x ↔ x=m :=
  ⟨fun e => expected_unique e (expected hc hb lc l₁ l₂ law h),
    fun e => by rw [e]; exact expected hc hb lc l₁ l₂ law h⟩

#print axioms expected
#print axioms identification
end Short.Phys.Occ
