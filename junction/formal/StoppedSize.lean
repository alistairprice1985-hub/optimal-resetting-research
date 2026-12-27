import StoppedLinear
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R}

def within (L B : R) (f : R → R) := ∀ x,Inside L x → -B≤f x ∧ f x≤B
structure Size (c b d e B : R) (U : Arbor.Tree R) : Prop where
  t : within c B U.trunk
  j : within b B U.bridge
  k : within d B U.back
  a : within e B U.side

theorem up (p : within L B f) : Nonneg L (dist B f) := by
  intro x h
  have :=p x h;unfold dist;grind
theorem dn (p : within L B f) : Nonneg L (dist B (pair (-2) f f)) := by
  intro x h
  have :=p x h;unfold dist pair;grind

theorem fromPair (u : Nonneg L (dist B f)) (v : Nonneg L (dist B (pair (-2) f f))) :
    within L B f := by
  intro x h
  have a:=u x h
  have b:=v x h
  unfold dist pair at *;grind

theorem sizeMajor (p : Equation c b d e s W U V H) (hc : CompleteUnit R)
    (a : 0<s) (b₀ : 0≤B) (t : Size c b d e (s*B) U) : Size c b d e B V := by
  obtain ⟨h,i,j,k⟩:=p.major hc a b₀ ⟨up t.t,up t.j,up t.k,up t.a⟩
  obtain ⟨h',i',j',k'⟩:=(combine p p hc (-2)).major hc a b₀ ⟨dn t.t,dn t.j,dn t.k,dn t.a⟩
  exact ⟨fromPair h h',fromPair i i',fromPair j j',fromPair k k'⟩

theorem within.loose (p : within L B f) (i : B≤C) : within L C f := by
  intro x h;have :=p x h;grind

theorem boundedTree (p : RegTree c b d e U) : ∃ B,0<B ∧ Size c b d e B U := by
  obtain ⟨A,h,i⟩:=p.trunk.bound
  obtain ⟨B,j,k⟩:=p.bridge.bound
  obtain ⟨C,l,m⟩:=p.back.bound
  obtain ⟨D,u,v⟩:=p.side.bound
  exact ⟨A+B+C+D,by grind,within.loose i (by grind),within.loose k (by grind),
    within.loose m (by grind),within.loose v (by grind)⟩
#print axioms sizeMajor

end Stopped
