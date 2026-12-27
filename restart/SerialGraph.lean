import Prescribed
import FiniteChain

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Degree FirstStep Transient FiniteChain
namespace SerialGraph
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- State i has i stages left. The last indexed state is the only one
with distinct outgoing rate a. State zero denotes absorption. -/
def states (n : Nat) := List.range' 1 n
def speed (a : R) (n i : Nat) : R := if i = n then a else 2
def graph (a : R) (n : Nat) : Mat R := fun i j _ =>
  (if j = i then speed a n i else 0) - (if j+1 = i then speed a n i else 0)

theorem size (n : Nat) : (states n).length = n := List.length_range'
theorem nd (n : Nat) : (states n).Nodup := List.nodup_range' 1
theorem member {n i : Nat} : i ∈ states n ↔ 0 < i ∧ i ≤ n := by
  simp only [states,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,_,_⟩; omega
  · intro h; exact ⟨i-1,by omega,by omega⟩

theorem goodGraph (a : R) (n i j : Nat) : Good (graph a n i j) :=
  Good.const _

variable {a r t M : R} {n i : Nat}

theorem positiveSpeed (ha : 0 < a) (n i : Nat) : 0 < speed a n i := by
  unfold speed
  split <;> grind

theorem action (a t : R) (n i : Nat) (hi : i+1 ∈ states n) (x : Nat → R) :
    act (states n) (fun j k => graph a n j k t) x (i+1) =
    x (i+1)*speed a n (i+1) - (if i = 0 then 0 else x i*speed a n (i+1)) := by
  let v := speed a n (i+1)
  let f := fun j => if j = i+1 then x j*v else 0
  let g := fun j => if j = i then -(x j*v) else 0
  have e : act (states n) (fun j k => graph a n j k t) x (i+1) =
      total (states n) (fun j => f j + g j) := by
    apply congrTotal
    intro j _
    unfold graph f g v
    simp only [Nat.succ.injEq]
    split <;> split <;> grind
  rw [e,plus,single _ (nd _) _ hi f (by intro j _ h; simp [f,h])]
  by_cases h : i = 0
  · rw [if_pos h,vanish _ g]
    · simp [f,v]; grind
    · intro j hj
      have := member.mp hj
      simp [g,show j ≠ i by omega]
  · have hi' : i ∈ states n := member.mpr (by have := member.mp hi; omega)
    rw [if_neg h,single _ (nd _) _ hi' g (by intro j _ h; simp [g,h])]
    simp only [g,f,v,if_true]; grind

/-- Statewise expected time with given reset continuation M. -/
def time (a : R) (n : Nat) (r M : R) : Nat → R
  | 0 => 0
  | i+1 => (1+speed a n (i+1)*time a n r M i+r*M)*(r+speed a n (i+1))⁻¹

theorem balance (ha : 0 < a) (hr : 0 ≤ r) (t M : R) (hi : i ∈ states n) :
    act (states n) (fun j k => graph a n j k t) (time a n r M) i +
      r*time a n r M i = 1+r*M := by
  cases i with
  | zero => have := member.mp hi; omega
  | succ i =>
    have sp := positiveSpeed ha n (i+1)
    have iv := Field.inv_mul_cancel (show r+speed a n (i+1) ≠ 0 by grind)
    rw [action _ _ _ _ hi]
    have e : (if i = 0 then 0 else time a n r M i*speed a n (i+1)) =
        time a n r M i * speed a n (i+1) := by
      split
      · subst i; rw [time]; grind
      · rfl
    rw [e,time]
    grind

theorem works (ha : 0 < a) (n : Nat) (t : R) :
    Works (states n) (fun i j => graph a n i j t) := by
  constructor
  · intro i _ j _ h
    have := positiveSpeed ha n i
    simp only [graph,if_neg (Ne.symm h)]
    split <;> grind
  · have ht (i : Nat) : 0 ≤ time a n 0 0 i ∧ (0 < i → 0 < time a n 0 0 i) := by
      induction i with
      | zero => rw [time]; grind
      | succ i ih =>
        have pos := positiveSpeed ha n (i+1)
        have nn := mul_nonneg (show 0 ≤ speed a n (i+1) by grind) ih.1
        have iv := Mixture.invPos (show 0 < 0+speed a n (i+1) by grind)
        have p := mul_pos (show 0 < 1+speed a n (i+1)*time a n 0 0 i+0*0 by grind) iv
        rw [time]; grind
    refine ⟨time a n 0 0,?_⟩
    intro i hi
    have b := balance ha (r:=0) (by grind) t 0 hi
    exact ⟨(ht i).2 (member.mp hi).1,by grind⟩

theorem row (ha : 0 < a) (n : Nat) (t : R) :
    Row (states n) (fun i j => graph a n i j t) := by
  intro i hi
  cases i with
  | zero => have := member.mp hi; omega
  | succ i =>
    rw [action _ _ _ _ hi]
    have := positiveSpeed ha n (i+1)
    split <;> grind

def law (w : R → List R) (i : Nat) (t : R) := (w t).getD (i-1) 0

theorem weighted (a r M : R) (ws : List R) (p : Nat → R) (s : Nat)
    (l : s + ws.length = n) (h : ∀ j, p (s+j+1) = ws.getD j 0) :
    total (List.range' (s+1) ws.length) (fun i => p i*time a n r M i) =
      steps a r M (time a n r M s) ws := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons,List.range'_succ,total,steps]
    have head : p (s+1) = w := by simpa [List.getD] using h 0
    rw [head]
    cases ws with
    | nil =>
      have e : s+1=n := by simpa using l
      simp only [List.length_nil,List.range'_zero,total,List.isEmpty_nil,if_true]
      rw [time,show speed a n (s+1) = a by simp [speed,e]]
      grind
    | cons v vs =>
      have l' : s+1+(v::vs).length = n := by simp only [List.length_cons] at *; omega
      have h' : ∀ j, p (s+1+j+1) = (v::vs).getD j 0 := by
        intro j
        rw [show s+1+j+1=s+(j+1)+1 by omega,h,List.getD_cons_succ]
      rw [ih (s+1) l' h']
      have ne : s+1 ≠ n := by simp only [List.length_cons] at l'; omega
      simp only [List.isEmpty_cons,Bool.false_eq_true,if_false]
      rw [time,show speed a n (s+1) = 2 by simp [speed,ne],show r+2=2+r by grind]

theorem totalMass (ws : List R) (p : Nat → R) (s : Nat)
    (h : ∀ j, p (s+j+1) = ws.getD j 0) :
    total (List.range' (s+1) ws.length) (fun i => p i*1) = ws.sum := by
  induction ws generalizing s with
  | nil => simp [total]
  | cons w ws ih =>
    rw [List.length_cons,List.range'_succ,total,List.sum_cons]
    have head : p (s+1) = w := by simpa [List.getD] using h 0
    have h' : ∀ j, p (s+1+j+1) = ws.getD j 0 := by
      intro j
      rw [show s+1+j+1=s+(j+1)+1 by omega,h,List.getD_cons_succ]
    rw [ih (s+1) h',head,Semiring.mul_one]

variable {w : R → List R}

theorem normal (len : ∀ t, (w t).length = n) (sum : ∀ t, (w t).sum = 1) :
    normalized (law w) (states n) := by
  intro t
  rw [blendTotal,← len t]
  exact (totalMass (w t) (fun i => law w i t) 0 (by intro j; simp [law])).trans (sum t)

theorem positiveWeight (len : (w t).length = n) (pos : ∀ v ∈ w t, 0 < v)
    (hi : i ∈ states n) : 0 < law w i t := by
  have h : i-1 < (w t).length := by have := member.mp hi; omega
  have p := pos _ (List.getElem_mem h)
  simpa [law,List.getD,List.getElem?_eq_getElem h] using p

theorem physical (ha : 0 < a) (len : (w t).length = n) (pos : ∀ v ∈ w t, 0 < v) :
    Physical (graph a n) (states n) (law w) t := by
  refine ⟨works ha n t,row ha n t,?_⟩
  intro i hi
  have := positiveWeight len pos hi
  grind

theorem solves (ha : 0 < a) (hr : 0 ≤ r) (len : (w t).length = n)
    (fixed : steps a r M 0 (w t) = M) :
    Solves (graph a n) (states n) (law w) t r M := by
  refine ⟨time a n r M,?_,?_⟩
  · have h := weighted (n:=n) a r M (w t) (fun i => law w i t) 0
      (by omega) (by intro j; simp [law])
    rw [len,time,fixed] at h
    exact h
  · intro i hi
    have h := actShift (nd n) (fun j k => graph a n j k t) r (time a n r M) i hi
    rw [balance ha hr t M hi] at h
    exact h

/-- The serial recursion and the Cramer quotient agree on the full
nonnegative rate range, including the no-reset boundary. -/
theorem meanEq (ha : 0 < a) (hr : 0 ≤ r) (len : ∀ s, (w s).length = n)
    (sum : ∀ s, (w s).sum = 1) (pos : ∀ v ∈ w t, 0 < v)
    (fixed : steps a r M 0 (w t) = M) :
    mean (graph a n) (states n) (law w) t r = M :=
  (((physical ha (len t) pos).uniqueMean (nd n) (normal len sum) hr).2 M |>.mp
    (solves ha hr (len t) fixed)).symm

theorem minimizesEq {f g : R → R} (h : ∀ x, 0 ≤ x → f x = g x) (x : R) :
    Sharp.Minimizes f x ↔ Sharp.Minimizes g x := by
  constructor
  · rintro ⟨hx,l⟩
    refine ⟨hx,?_⟩
    intro y hy
    rw [← h _ hx,← h _ hy]
    exact l y hy
  · rintro ⟨hx,l⟩
    refine ⟨hx,?_⟩
    intro y hy
    rw [h _ hx,h _ hy]
    exact l y hy

#print axioms meanEq
end SerialGraph
