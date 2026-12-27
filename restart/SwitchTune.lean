import SwitchTilt
import SwitchBands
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


inductive Ready (V : (Nat → R) → R → R → R) : (R → Prop) → List (Site R) → Prop
| nil (T : R → Prop) : Ready V T []
| next {T : R → Prop} {j : Site R} {xs : List (Site R)} {p H τ : R}
    (head : Level T p H τ j xs) (b : Bounds (fun X => V X j.c) T j)
    (rest : Ready V (fun r => r≤j.cut) xs) : Ready V T (j::xs)

theorem ready (p : Plan H τ T (steep ys) xs)
    (v : ValidList ys) (u : (ids (ys++xs)).Nodup)
    (a : mass (ys++xs)≤1) (h : 0≤H) (s : Shape V A E H (ys++xs)) :
    Ready V T xs := by
  induction xs generalizing ys T with
  | nil => exact .nil T
  | cons j xs ih =>
    cases p with
    | next hd tail =>
      have nd := u
      unfold ids at nd
      rw [List.map_append,List.map_cons] at nd
      have nt := List.pairwise_append.mp nd
      have ht : Slice j ys xs H τ T := by
        refine ⟨hd,v,tail.info.1,?_,(List.nodup_cons.mp nt.2.1).1,?_,h⟩
        · intro m; exact nt.2.2 _ m _ (by simp) rfl
        change mass (assembly ys j xs) ≤ 1 at a
        rw [splitMass] at a
        have := v.massNN; have := tail.info.1.massNN; grind
      apply Ready.next hd (s.bounds ht)
      have e : steep (ys++[j])=steep ys+j.steep := by
        unfold steep; rw [Permutations.totalAppend]; simp [total]; grind
      refine ih (ys:=ys++[j]) (by rw [e]; exact tail) ?_ ?_ ?_ ?_
      · intro i m
        rcases List.mem_append.mp m with l|l
        · exact v _ l
        have : i=j := by simpa using l
        subst i; exact hd.toValid
      · simpa using u
      · simpa using a
      simpa using s

theorem Ready.select (hc : CompleteUnit R) (p : Ready V T xs)
    (d : (ids xs).Nodup) (w : ∀ c, 0<c → Compact (fun X => V X c)) :
    ∃ X, Cube X ∧ ∀ j∈xs, Equal j (V X j.c) := by
  apply simultaneous hc d
  clear d
  induction p with
  | nil => simp
  | next hd b _ ih =>
    intro j l
    rcases List.mem_cons.mp l with rfl|l
    · exact windows hd.toValid hd.dp (w _ hd.cp) b
    exact ih _ l

def Reverses (f M : R → R → R) :=
  ∀ c, 0<c → ∀ x y, 0≤x → 0≤y → (f c x ≤ f c y ↔ M c y ≤ M c x)

theorem Ready.schedule (p : Ready V T xs) (lo : ∀ x, x<0 → T x)
    (v : Cube X) (e : ∀ j∈xs, Equal j (V X j.c))
    {M : R → R → R} (rev : Reverses (V X) M) : Schedule M (costs xs) T := by
  induction p with
  | nil => exact .base _
  | @next T j xs _ _ _ hd b _ ih =>
    have pl := hd.dp
    have ps := hd.small
    have sub : ∀ x, x≤j.cut → T x := by
      intro x l; by_cases h : x<0
      · exact lo x h
      exact hd.limit x (by grind) (by grind)
    have old := ih (by intros; grind) (fun j m => e j (by simp [m]))
    obtain ⟨x,y,⟨xp,xw,xu⟩,⟨yp,yl,yu⟩,eq⟩ := e j (by simp)
    have top : ∀ t, T t → 0≤t → V X j.c t ≤ V X j.c y := by
      intro t m l
      by_cases h : t≤j.cut
      · exact yu _ l h
      by_cases q : Window j t
      · rw [←eq]; exact xu _ l q
      exact le_trans (b.outside X v t (by grind) m q) (yu 0 (by grind) (by grind))
    apply Schedule.add (a:=y) (b:=x) old hd.order
    refine ⟨hd.cp,sub,?_,?_,yl,⟨sub _ yl,yp,?_⟩,⟨hd.limit _ xp xw.2,xp,?_⟩⟩
    · have := xw.1; intros; grind
    · intros; grind
    · exact fun t m l => (rev _ hd.cp t y l yp).mp (top t m l)
    intro t m l; apply (rev _ hd.cp t x l xp).mp; rw [eq]; exact top t m l

#print axioms ready
#print axioms Ready.schedule
end Switch.Design
