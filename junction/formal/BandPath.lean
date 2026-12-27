import BandCoeff
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {T : Type} {l : Law T R (fun _ => True)} {X : T → R}
open Short.Vol Short.Taylor
variable {A : Nat → R} {F G : R → R} {Y : R} {C S : R → R → R}
theorem continuity (Y : R) (p : Short.D F G) : Cont Y (fun _ r => F r) := by
  intro y r _ hr e he
  obtain ⟨s,K,hs,hk,l⟩ := localBound p hr
  obtain ⟨d,hd,i,j⟩ := smaller hs (mul_pos he (inv_pos_iff.mpr hk))
  have h := (lt_mul_inv_iff_mul_lt _ _ hk).mp j
  refine ⟨d,hd,?_⟩
  intro z t _ ht _ _ u v
  have := l d (le_of_lt hd) i t ht (le_of_lt u) (le_of_lt v)
  grind

theorem tail3 (hc : CompleteUnit R) (Y : R) (a : Entire A) (f : Represents A F) :
    ∃ H : R → R, Cont Y (fun _ r => H r) ∧ (∀ r, 0 ≤ r → 0 ≤ H r) ∧
      ∀ r, 0 ≤ r → F r=A 0+r*(A 1+r*(A 2+r*H r)) := by
  obtain ⟨U,u⟩ := a.offset.represent hc
  obtain ⟨V,v⟩ := a.offset.offset.represent hc
  obtain ⟨W,w⟩ := a.offset.offset.offset.realize hc
  refine ⟨_,continuity Y w.curve.diff,fun _ hr => (w.signs _ hr).2.1,?_⟩
  intro r hr
  rw [transferOffset a f u hr,transferOffset a.offset u v hr,
    transferOffset a.offset.offset v w.val hr]
  rfl

structure Fit (C S : R → R → R) (p : Cr.Path R Y) : Prop where
  cos : ∀ y r, 0 ≤ r → C r 1=1+r*p.P.atR y r
  sin : ∀ y r, 0 ≤ r → S r 1=p.S.atR y r

theorem path (hc : CompleteUnit R) (Y : R) (k : Pair (unitK hc) C S) :
    ∃ p : Cr.Path R Y, Fit C S p := by
  have l := endpoint (zero_le_one (R:=R))
  have u := k.cos.entire l
  have v := k.sin.entire l
  obtain ⟨U,t⟩ := u.offset.represent hc
  obtain ⟨F,f,p,i⟩ := tail3 hc Y u.offset t
  obtain ⟨G,g,q,j⟩ := tail3 hc Y v (k.sin.represent hc k.cos l)
  obtain ⟨a,b,c,d⟩ := firstC hc
  obtain ⟨x,y,z⟩ := firstS hc
  refine ⟨⟨F,G,f,g,p,q⟩,?_,?_⟩
  · intro _ r hr
    have l1 := i r hr
    simp only [shift,Nat.reduceAdd,b,c,d] at l1
    have h := transferOffset u (k.cos.represent hc k.cos l) t hr
    rw [a,l1] at h
    exact h
  intro _ r hr
  have l1 := j r hr
  rw [x,y,z] at l1
  exact l1

#print axioms path
end Band
