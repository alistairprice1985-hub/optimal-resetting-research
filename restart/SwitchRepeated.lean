import SwitchScale
import SwitchExist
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

/-- Rescaling an arbitrary generator with an exact prescribed set at one
positive overhead places that tie at any other chosen positive overhead. -/
theorem moveTie {s h : R} (sp : 0<s) (e : s*c=h)
    (ok : Physical H xs p t) (nd : xs.Nodup) (norm : normalized p xs)
    (ys : List R) (pos : ∀ x ∈ ys, 0<x)
    (mins : ∀ x, Sharp.Minimizes (withDelay H xs p t h) x ↔ x∈ys ∨ x=0) :
    ∀ x, Min (withDelay (speedup s H) xs p t) c x ↔ x ∈ 0::ys.map (s*·) := by
  intro x
  constructor
  · intro m
    let r := x/s
    have z : s*r=x := by have := Critical.denom (x:=x) sp; unfold r; grind
    have rp : 0≤r := by apply (mul_le_mul_iff_of_pos_left sp).mp; have := m.nonneg; grind
    have j := equivalent sp ok nd norm c rp
    rw [e,z,mins] at j
    rcases j.mp m with a|a
    · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨r,a,z⟩))
    exact List.mem_cons.mpr (.inl (by grind))
  intro m
  rcases List.mem_cons.mp m with rfl|m
  · have j := equivalent sp ok nd norm c (le_refl _)
    rw [e,mins,show s*0=0 by grind] at j
    exact j.mpr (.inr rfl)
  obtain ⟨r,l,rfl⟩ := List.mem_map.mp m
  have j := equivalent sp ok nd norm c (le_of_lt (pos r l))
  rw [e,mins] at j
  exact j.mpr (.inl l)

/-- Exact realization of a block at any prescribed cost. The transient
path is directed and every listed state has positive starting mass. -/
theorem repeated (cp : 0<c) (ys : List R) (ord : ys.Pairwise (· < ·))
    (pos : ∀ x ∈ ys, 0<x) :
    let N := 2*ys.length+1
    ∃ (a s : R) (ws : List R), 0<a ∧ 0<s ∧
      let H := speedup s (graph a N)
      let p := SerialGraph.fixed ws
      let rs := 0::ys.map (s*·)
      Ready H (states N) p N ∧ rs.length=ys.length+1 ∧ rs.Pairwise (· < ·) ∧
      ∀ x, Min (withDelay H (states N) p 0) c x ↔ x ∈ rs := by
  let N := 2*ys.length+1
  obtain ⟨a,ap,u⟩ := PaidKnots.prescribed (R:=R) ys.length true (by simp)
  obtain ⟨h,ws,w,_,_,mins⟩ := u ys rfl pos
  let s := h/c
  have e : s*c=h := Critical.denom cp
  have sp : 0<s := by apply (mul_lt_mul_iff_of_pos_right cp).mp; have := w.price; grind
  have f : Ready (graph a N) (states N) (SerialGraph.fixed ws) N := w.physical
  refine ⟨a,s,ws,ap,sp,readySpeed sp f,by simp,?_,?_⟩
  · apply List.pairwise_cons.mpr
    constructor
    · intro x hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      exact mul_pos sp (pos r hr)
    apply List.pairwise_map.mpr
    exact ord.imp (by intro x y l; exact mul_lt_mul_of_pos_left l sp)
  apply moveTie sp e (f.valid 0 (by grind) (by grind)) f.distinct f.norm ys pos
  intro x
  have i := mins x
  simpa only [PaidKnots.objective,true_and] using i

theorem saturated (hc : CompleteUnit R) (newton : ConservativeNewton R)
    (w : Ready H xs p (2*k+1))
    {rs : List R} (l : rs.length=k+1) (o : rs.Pairwise (· < ·))
    (cp : 0<c) (mins : ∀ x, Min (withDelay H xs p 0) c x ↔ x ∈ rs) :
    ∀ e, 0<e → e≠c → ∃ x, Min (withDelay H xs p 0) e x ∧
      ∀ y, Min (withDelay H xs p 0) e y → x=y := by
  intro e ep ne
  have ok := w.valid 0 (by grind) (by grind)
  obtain ⟨x,u⟩ := attained hc w.smoothH w.distinct w.smoothP w.norm ok ep
  refine ⟨x,u,fun y v => exclusive ?_ l ⟨cp,o,fun r hr => (mins r).mpr hr⟩ ep ne u v⟩
  intro bs ord good
  have := switches hc newton w.smoothH w.distinct w.smoothP w.norm ok bs ord good
  rw [w.length] at this; omega

def knots (R : Type) [Field R] : Nat → List R
| 0 => []
| n+1 => knots R n ++ [((n:R)+1)]

theorem ordered (n : Nat) :
    (knots R n).length=n ∧ (knots R n).Pairwise (· < ·) ∧
    ∀ x ∈ knots R n, 0<x ∧ x≤(n:R) := by
  induction n with
  | zero => simp [knots]
  | succ n ih =>
    rw [knots,Semiring.natCast_succ]
    refine ⟨by simp [ih.1],List.pairwise_append.mpr ⟨ih.2.1,by simp,?_⟩,?_⟩
    · intro x hx y hy
      have := (ih.2.2 x hx).2
      simp at hy; grind
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · have := ih.2.2 x h; grind
    simp at h
    have := P.natBound (R:=R) n
    grind

/-- The numerical upper bound is sharp at every odd state count, with
all switches at any one prescribed positive cost. -/
theorem sharp (hc : CompleteUnit R) (newton : ConservativeNewton R)
    (cp : 0<c) (k : Nat) :
    ∃ (H : Mat R) (xs : List Nat) (p : Nat → R → R) (rs : List R),
      Ready H xs p (2*k+1) ∧ rs.length=k+1 ∧ rs.Pairwise (· < ·) ∧
      (∀ x, Min (withDelay H xs p 0) c x ↔ x ∈ rs) ∧
      ∀ e, 0<e → e≠c → ∃ x, Min (withDelay H xs p 0) e x ∧
        ∀ y, Min (withDelay H xs p 0) e y → x=y := by
  obtain ⟨l,u,v⟩ := ordered (R:=R) k
  obtain ⟨a,s,ws,_,_,w,len,ord,m⟩ := repeated cp (knots R k) u (fun x hx => (v x hx).1)
  rw [l] at w len m
  exact ⟨_,_,_,_,w,len,ord,m,saturated hc newton w len ord cp m⟩

#print axioms repeated
#print axioms sharp
end Switch
