import FixedIterate
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
variable {xs : List R} {e t K L w : R}

theorem limitId (hc : CompleteUnit R) (ep : 0 < e) (u : Nodes xs)
    (lo : -L ≤ t) (hi : t ≤ L)
    (s : Nat → R → R) (v : Nat → R → R)
    (b : ∀ i, Bound xs.length B (s i)) (bp : Bound xs.length B p)
    (l : ∀ i, Bound xs.length (2*K*halves e i) (fun x => p x-s i x))
    (r : ∀ i, Bound (xs.length+xs.length) (2*K*halves e i) (fun x => q x-v i x))
    (err : ∀ i, Bound (xs.length+xs.length) (halves e i) (error xs t (s i) (v i)))
    (lx : -1 ≤ x) (ux : x ≤ 1) : error xs t p q x = 0 := by
  let n := xs.length
  let A := ((1+(n:R))*(2*K) + L*((n:R)+1)*(B+B)*(2*K)) +
    (((n:R)+1)*3^n*(2*K)+1)
  let N := n+(n+n)+1
  have h (i : Nat) : Bound N (A*halves e i) (error xs t p q) := by
    have s1 := eBound (l i) (a:=1) (le_refl _)
    have s2 := Universal.times (bmul (plus bp (b i)) (l i)) lo hi
    have a := bmul (rootBound u) (r i)
    have s3 := negB (shift (bpos a) a)
    have s4 := err i
    have id : error xs t p q = fun z =>
        E 1 (fun y => p y-s i y) z+t*((p z+s i z)*(p z-s i z))+
        (-(z*(roots xs z*(q z-v i z)))+error xs t (s i) (v i) z) := by
      funext z
      obtain ⟨_,_,d⟩ := (asExpr bp).diff
      obtain ⟨_,_,f⟩ := (asExpr (b i)).diff
      unfold error
      rw [eqE (d.sub f),eqE d,eqE f]
      grind
    rw [id]
    unfold A N n
    exact mono (plus (plus (pad s1 (by omega)) (pad s2 (by omega)))
      (plus s3 (pad s4 (by omega)))) (by grind)
  let C := ((N:R)+1)*A
  have bd (i : Nat) : -(halves e i*C) ≤ error xs t p q x ∧ error xs t p q x ≤ halves e i*C := by
    have := atUnit (h i) lx ux
    unfold C
    grind
  have cp : 0 ≤ C := by
    have l := bd 0
    apply (mul_le_mul_iff_of_pos_left ((halvesOk ep).pos 0)).mp; grind
  have j := vanishes hc ep (show 0 < C+1 by grind) (a:=error xs t p q x) (by
    intro n; have := bd n; have := (halvesOk ep).pos n; grind)
  have k := vanishes hc ep (show 0 < C+1 by grind) (a:=-error xs t p q x) (by
    intro n; have := bd n; have := (halvesOk ep).pos n; grind)
  grind

theorem solve (hc : CompleteUnit R) (u : Nodes xs) (h : Config xs.length K L e t) :
    ∃ p q, Bound xs.length (3^xs.length+2*K*e) p ∧
      Bound (xs.length+xs.length) (2*K*e) q ∧
      ∀ x, -1 ≤ x → x ≤ 1 → error xs t p q x = 0 := by
  let a : ∀ i, Stage xs K e t i :=
    Nat.rec (motive:=fun i => Stage xs K e t i)
      (Classical.choose (h.first u)) (fun _ s => Classical.choose (h.next u s))
  have k (i : Nat) : Bound xs.length (halves (K*e) i) (fun x => (a (i+1)).p x-(a i).p x) ∧
      Bound (xs.length+xs.length) (halves (K*e) i) (fun x => (a (i+1)).q x-(a i).q x) := by
    rw [show halves (K*e) i=K*halves e i by unfold halves; grind]
    exact Classical.choose_spec (h.next u (a i))
  have b := halvesOk (mul_pos h.kp h.epos)
  obtain ⟨p,l⟩ := complete hc b (fun i => (a i).p) (fun i => (k i).1)
  obtain ⟨q,r⟩ := complete hc b (fun i => (a i).q) (fun i => (k i).2)
  have z : halves e 0=e := by unfold halves; grind
  have w : halves (K*e) 0=K*e := by unfold halves; grind
  have ps : Bound xs.length (3^xs.length+2*K*e) p := by
    have id : p=(fun x => (a 0).p x+(p x-(a 0).p x)) := by funext; grind
    rw [id]
    exact mono (plus (a 0).pbound (l 0)) (by rw [z,w]; grind)
  have qs : Bound (xs.length+xs.length) (2*K*e) q := by
    have id : q=(fun x => (a 0).q x+(q x-(a 0).q x)) := by funext; grind
    rw [id]
    exact mono (plus (a 0).qbound (r 0)) (by rw [z,w]; grind)
  refine ⟨p,q,ps,qs,?_⟩
  intro x lx ux
  apply limitId (K:=K) hc h.epos u h.lo h.hi (fun i => (a i).p) (fun i => (a i).q) _ ps
    _ _ (fun i => (a i).err) lx ux
  · intro i; exact mono (a i).pbound (by have := mul_pos h.kp ((halvesOk h.epos).pos i); grind)
  · intro i; exact mono (l i) (by unfold halves; grind)
  · intro i; exact mono (r i) (by unfold halves; grind)

#print axioms solve
end Fixed
