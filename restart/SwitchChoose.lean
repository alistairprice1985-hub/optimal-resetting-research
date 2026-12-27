import SwitchAnti
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}


variable {cs ds : List R}

def Wins (M : R → R → R) (z : Bool) (cs : List R) :=
  Realizes M cs ∧ (z=true → ∀ c∈cs, ∀ r, Min M c r → 0<r)

theorem design (hc : CompleteUnit R) (b : 0<B) (bd : ∀ c∈costs xs, c≤B)
    (plan : Plan H τ (fun _ => True) 0 xs) (q : H=extra z B τ)
    (tp : 0<τ) (sm : 1000*(mass xs+H)≤1) :
    ∃ X u, Safe z xs u τ H X ∧ Wins (paid z xs u τ H X) z (costs xs) := by
  obtain ⟨v,l,nd⟩ := plan.info
  have hn : 0≤H := by rw [q]; exact extraNN z b tp
  let u := τ/32
  have ue : u*32=τ := denom (by grind)
  have w (X : Nat → R) (p : Cube X) : Safe z xs u τ H X := by
    refine ⟨v,fun j m => (l j m).1,nd,by grind,by grind,hn,?_,p⟩
    intro h; rw [q,h]; rfl
  have r := ready (ys:=[]) (V:=score xs τ H) plan (by simp [ValidList]) nd
    (show mass xs≤1 by grind) hn (profile tp hn v sm)
  obtain ⟨X,p,e⟩ := r.select hc nd (fun _ cp Y a _ _ al ab => (w Y a).compact sm hc cp al ab)
  have g := w X p
  have m := r.schedule (by simp) p e (g.reverse sm)
  have n : ((states z xs).length-1)/2=(costs xs).length := by
    rw [stateCount]; cases z <;> simp [costs] <;> omega
  refine ⟨X,u,g,physicalRealizes hc g.goodGraph (stateND z nd) g.goodPoint (normal z nd)
    g.physical n m,?_⟩
  intro t c member x a
  have cp : 0<c := by
    obtain ⟨j,jm,rfl⟩ := List.mem_map.mp member
    exact (v _ jm).cp
  have h := (g.reverse sm _ cp τ x (le_of_lt tp) a.nonneg).mpr (a.best τ (le_of_lt tp))
  have s : score xs τ H X c 0 < score xs τ H X c τ := by
    rw [q,t] at sm ⊢
    exact above tp b v sm p cp (bd _ member)
  have := a.nonneg
  grind

theorem finiteCap (xs : List R) : ∃ B, 0<B ∧ ∀ c∈xs, c≤B := by
  induction xs with
  | nil => exact ⟨1,by grind,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,p,h⟩ := ih
    by_cases q : x≤b
    · exact ⟨b,p,by simp [q]; exact h⟩
    exact ⟨x,by grind,by intro c m; rcases List.mem_cons.mp m with rfl|m
                         · exact le_refl _
                         have := h _ m; grind⟩

theorem grid (z : Bool) (b : 0<B) (pos : ∀ c∈cs, 0<c) (ord : cs.Pairwise (· ≤ ·)) :
    ∃ (xs : List (Site R)) (τ : R), costs xs=cs ∧ 0<τ ∧
      1000*(mass xs+extra z B τ)≤1 ∧ Plan (extra z B τ) τ (fun _ => True) 0 xs := by
  have cap : Cap (fun _ => True) 0 cs := by
    refine ⟨⟨1,by grind,by simp⟩,?_⟩
    intro c m _ _ _; have := pos c m; grind
  have d : (1:R)/1000*1000=1 := denom (by grind)
  obtain ⟨xs,τ,e,t,_,l,p⟩ := build z b cs pos ord cap (le_refl 0)
    (show (0:R)<1/1000 by grind) (show (0:R)<1 by grind)
  exact ⟨xs,τ,e,t,by grind,p⟩

#print axioms design
end Switch.Design
