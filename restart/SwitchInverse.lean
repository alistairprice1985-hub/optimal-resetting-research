import SwitchChoose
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

theorem sortCosts (cs : List R) : ∃ ds, List.Perm ds cs ∧ ds.Pairwise (· ≤ ·) := by
  classical
  let p := fun x y : R => decide (x≤y)
  have h : ∀ a b c, p a b → p b c → p a c := by
    simp [p]; exact fun _ _ _ => le_trans
  have q : ∀ a b, (p a b || p b a)=true := by
    simp [p]; intros; grind
  refine ⟨_,List.mergeSort_perm cs p,?_⟩
  simpa [p] using List.pairwise_mergeSort h q cs

theorem copiesPerm (p : List.Perm ds cs) (c : R) : copies c ds=copies c cs := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [copies,ih]
  | swap x y xs => simp only [copies]; split <;> split <;> rfl
  | trans _ _ a b => exact a.trans b

theorem Wins.perm {M : R → R → R} (v : Wins M z ds) (p : List.Perm ds cs) :
    Wins M z cs := by
  refine ⟨?_,fun e c m => v.2 e c (p.mem_iff.mpr m)⟩
  intro c l; rw [←copiesPerm p]; exact v.1 _ l

theorem inverseFinite (hc : CompleteUnit R) (z : Bool) (cs : List R)
    (pos : ∀ c∈cs, 0<c) :
    ∃ (F : Matrix R) (ks : List Nat),
      ks.length=2*cs.length+1+z.toNat ∧ ks.Nodup ∧ 0∈ks ∧
      normalized (point R) ks ∧
      FiniteChain.Physical (Transient.fixed F) ks (point R) 0 ∧
      (∀ i∈ks, 0 < act ks F (fun _ => 1) i) ∧
      Wins (FiniteChain.withDelay (Transient.fixed F) ks (point R) 0) z cs := by
  obtain ⟨ds,perm,ord⟩ := sortCosts cs
  obtain ⟨B,b,bound⟩ := finiteCap ds
  obtain ⟨xs,τ,e,t,sm,plan⟩ := grid z b (fun c l => pos _ (perm.mem_iff.mp l)) ord
  obtain ⟨X,u,g,w⟩ := design hc b (by rw [e]; exact bound) plan (z:=z) rfl t sm
  refine ⟨(model z xs u τ (extra z B τ) X).matrix,states z xs,?_,stateND z g.nd,
    by simp [states], normal z g.nd,g.physical,fun _ l => g.kill l,w.perm ?_⟩
  · rw [stateCount,←perm.length_eq,←e]; simp [costs]
  rw [e]; exact perm

#print axioms inverseFinite
end Switch.Design
