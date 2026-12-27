import SwitchEvents
import FixedPaid
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

open FiniteChain SerialGraph
/-- A single irreducible generator before the positive knots and the cost
are chosen. All sufficiently small positive costs are available. The law
can be arbitrarily close to uniform. -/
theorem dense (hc : CompleteUnit R) (k : Nat) :
    ∃ (H : Mat R) (xs : List Nat), xs.length=2*(k+1)+1 ∧
      (∀ i∈xs, ∀ j∈xs, i≠j → H i j 0<0) ∧
      ∀ (a : R), 0<a → ∀ ys : List R, ys.length=k+1 → ys.Pairwise (· < ·) →
        (∀ y∈ys, 0<y) → ∃ ρ : R, 0<ρ ∧ ∀ c, 0<c → c<ρ →
          ∃ u : Nat → R, Ready H xs (fun i _ => u i) (2*(k+1)+1) ∧
          (∀ i∈xs, -a<u i-Fixed.center R (2*(k+1)) ∧ u i-Fixed.center R (2*(k+1))<a) ∧
          let M := withDelay H xs (fun i _ => u i) 0
          (∀ x, Min M c x ↔ x∈0::ys) ∧
          ∀ e, 0<e → e≠c → ∃ x, Min M e x ∧ ∀ y, Min M e y → x=y := by
  let n := 2*k+1
  obtain ⟨δ,v⟩ := Fixed.safeExists (R:=R) (n+1)
  let H := Fixed.H (n+1) δ
  let xs := Fixed.states (n+1)
  have eq : n+1=2*(k+1) := by unfold n; omega
  have len : xs.length=2*(k+1)+1 := by rw [Fixed.size,eq]
  refine ⟨H,xs,len,fun i _ j _ ne => Fixed.strict v 0 ne,?_⟩
  intro a ap ys ly ord pos
  obtain ⟨ρ,rp,j⟩ := Fixed.paid hc v ap (xs:=ys) (z:=true)
    (fun x hx => le_of_lt (pos _ hx)) (by rw [ly]; simp; unfold n; omega)
  refine ⟨ρ,rp,?_⟩
  intro c cp cu
  obtain ⟨m,mp,u,z,ok,w⟩ := j c cp cu
  let p := fun i (_ : R) => u i
  have r : Ready H xs p (2*(k+1)+1) :=
    ⟨len,Fixed.nd _,fun _ _ => Good.const _,fun _ => Good.const _,z.norm,fun _ _ _ => ⟨ok.escape,ok.row,ok.mass⟩,
      fun _ _ _ => z.pos⟩
  have opt (x : R) : Min (withDelay H xs p 0) c x ↔ x∈0::ys := by
    have j0 := (w 0 (le_refl _)).2.mpr (.inr ⟨rfl,rfl⟩)
    constructor
    · intro l
      have h : Fixed.delayed (n+1) δ u c x ≤ Fixed.delayed (n+1) δ u c 0 :=
        l.best _ (le_refl _)
      have b := (w x l.nonneg).1
      rcases (w x l.nonneg).2.mp (by grind) with q|q
      · exact List.mem_cons.mpr (.inr q)
      exact List.mem_cons.mpr (.inl q.2)
    intro l
    have xp : 0≤x := by
      rcases List.mem_cons.mp l with rfl|q
      · exact le_refl _
      exact le_of_lt (pos x q)
    have f := (w x xp).2.mpr (by
      rcases List.mem_cons.mp l with q|q
      · exact .inr ⟨rfl,q⟩
      exact .inl q)
    refine ⟨xp,?_⟩
    intro y yp
    exact le_trans (show Fixed.delayed (n+1) δ u c x ≤ m by grind) (w _ yp).1
  refine ⟨u,r,?_,opt,saturated hc matrixNewton r (by simp [ly]) (List.pairwise_cons.mpr ⟨pos,ord⟩) cp opt⟩
  rw [←eq]; exact z.close

#print axioms dense
end Switch
