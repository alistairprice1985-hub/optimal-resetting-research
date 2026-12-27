import DiskInputs
import DiskPartition
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {m : Nat → R → R} {F : Plane R} {u v' : Nat → R}
variable {M : R → YLow.Jet R} {φ : R → R}

theorem Gapped.gap (hc : CompleteUnit R) (hk : 0 < K) (hz : 0 < Z) (pm : 0 < A)
    (ha : 12800 ≤ B) (d : Moments.Ladder m (n+1))
    (o : Outer F m n K Z A) (tan : Tangent F Z (2^184))
    (e : 1 ≤ 4*F Z 0) (p : Gapped F m n K Z A B D)
    (roots : Moments.Roots (Moments.Stationary m) n b u) (endp : K*b ≤ Z^2) :
    GapData n Z B D := by
  refine ⟨by grind,?_⟩
  intro t ht z
  obtain ⟨k,G,q,g⟩ := p t ht z
  obtain ⟨i,j,u1,v1,u2,v2,h,l,r⟩ := splitList hc hk roots hz ht endp
  have si : i ≤ n := by omega
  have sj : j ≤ n := by omega
  have d1 : Moments.Ladder m (i+1) := fun a b => d a (by omega)
  have d2 : Moments.Ladder m (j+1) := fun a b => d a (by omega)
  have inside := g.series.interior hc hk d1 l.root l.scale l.pos si
  have outside := o.series.interior hc hk d2 r.root r.scale r.pos sj
  have cost : 64*((200:Nat):R) ≤ B := by rw [show ((200:Nat):R)=200 from Semiring.natCast_eq_ofNat 200]; grind
  exact ⟨k,200,i,j,v1,v2,_,F,G,h,q,cost,tan,expCost R,g.poleData hc ht pm e,
    l.band,inside,r.band,outside⟩

/-- No assumption on Jensen products, maximum principles, or zero
    counts appears here. Arithmetic constants are deliberately loose. -/
def Input (m : Nat → R → R) (n : Nat) (K Z A D r : R) (M : YLow.Jet R) :=
  ∃ F : Plane R, (M.v)^2*F Z 0 = (r*M.d)^2 ∧ Outer F m n K Z M.v ∧
    (Gapped F m n K Z M.v A D ∨ Slow m n K Z A D)

theorem normalization {J : YLow.Jet R} (p : 0 < J.v) (e : J.v ≤ 2*r*J.d)
    (w : J.v^2*F Z 0 = (r*J.d)^2) : 1 ≤ 4*F Z 0 := by
  have v := Count.product (show 0 ≤ J.v by grind) (show 0 ≤ J.v by grind) e e
  apply (mul_le_mul_iff_of_pos_left (square p)).mp
  rw [show J.v^2*(4*F Z 0) = 4*(J.v^2*F Z 0) by grind,w]
  grind

theorem atCrossing (hc : CompleteUnit R) (hk : 1 ≤ K) (ha : 12800 ≤ A)
    (s : High.Spectrum K v' φ) (path : ∀ r, 0 < r → High.Transfer r (φ r) (M r))
    (compat : ∀ r, 0 < r → (M r).d = -m 1 r)
    (d : Moments.Ladder m (n+1)) (roots : Moments.Roots (Moments.Stationary m) n b u)
    (pr : 0 < r) (cross : 2*φ r = 3) (scale : Z^2 = K*r) (hz : 1 ≤ Z)
    (input : Input m n K Z A D r (M r)) : Data m n r K Z A D := by
  obtain ⟨F,w,o,branches⟩ := input
  obtain ⟨p,j,_⟩ := High.anchor pr (path r pr) (by grind)
  have e := normalization p j w
  have hZ : 0 < Z := by grind
  have t := o.tangent hc hZ p e
  rcases branches with g|slow
  · have t1 : Moments.Roots (Moments.Stationary m) n r u := by
      refine ⟨?_,roots.mono,roots.vanish⟩
      intro i hi
      have l := (roots.range i hi).1
      refine ⟨l,?_⟩
      by_cases k : r ≤ u i
      · have v := roots.zero hi
        change m 1 (u i) = 0 at v
        have := s.mono (show 0 ≤ r by grind) k
        have res := (High.anchor l (path (u i) l) (by grind)).2.2
        rw [compat _ l,v] at res
        grind
      grind
    exact Or.inl (g.gap hc (by grind) hZ p ha d o t e t1 (by grind))
  exact slow.band hc (by grind) ha d o t

theorem full (hc : CompleteUnit R) (hk : 1 ≤ K) (ha : 12800 ≤ A) (hd : 1 ≤ D)
    (s : High.Spectrum K v' φ) (path : ∀ r, 0 < r → High.Transfer r (φ r) (M r))
    (compat : ∀ r, 0 < r → (M r).d = -m 1 r)
    (d : Moments.Ladder m (n+1)) (roots : Moments.Roots (Moments.Stationary m) n b u)
    (input : ∀ r Z, 0 < r → 1 ≤ K*r → r ≤ 384 → 2*φ r = 3 → Z^2 = K*r →
      1 ≤ Z → Input m n K Z A D r (M r)) :
    (n:R)^4 ≤ 1000000000000000*A^12*K*D^2 :=
  DiskProof.upper hc hk (by grind) hd s path compat d roots
    (fun r Z p l a e q z =>
      atCrossing hc hk ha s path compat d roots p e q z (input _ _ p l a e q z))

#print axioms full

end DiskProof
