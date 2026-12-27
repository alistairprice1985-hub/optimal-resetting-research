import BridgeGeometry
import BridgeJ
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R] {q : Model R} {M : R} {u : C R}

theorem Near.avoid {P : R → R → Prop} (p : Near x y P) (b : R) :
    ∃ i j, b+j ≠ 0 ∧ P i j := by
  by_cases z : b+y = 0
  · obtain ⟨d,l,m⟩ := p
    obtain ⟨e,h,k,_⟩ := smaller l l
    exact ⟨x,y+e,by grind,m x _ (DiskProof.center l _) (by unfold Close; grind)⟩
  exact ⟨x,y,z,p.at⟩

theorem centerCont (u : C R) :
    Cont (fun i j => sqn (u+C.mk i j)) x y :=
  ((Cont.const u.re).add Cont.real).sq.add ((Cont.const u.im).add Cont.imag).sq

theorem nearby (p : 0 < A) (h : mag (u+C.mk x y) < A) :
    Near x y (fun i j => mag (u+C.mk i j) ≤ A) := by
  have t := magNN (u+C.mk x y)
  have e : sqn (u+C.mk x y) < A^2 := by
    have := mul_pos (show 0 < A-mag (u+C.mk x y) by grind)
      (show 0 < A+mag (u+C.mk x y) by grind)
    change ((u+C.mk x y).re)^2+((u+C.mk x y).im)^2 < A^2
    rw [←magSq]; grind
  apply ((centerCont u).upper e).imp
  intro i j b
  apply sq_le (by grind)
  rw [magSq]
  exact le_of_lt b

/-- A continuous extension of the pole-cleared mean inherits the estimate
    even on the real axis, including at an actual spectral pole. -/
theorem Reference.extend (h : Reference q r M) (ht : 0 < t) (small : 16*t^2 ≤ r)
    (split : Cut q t n k) {U V : Plane R} (p : Cont U x y) (s : Cont V x y)
    (a : mag (u+C.mk x y) < 90*t^2)
    (eq : Near x y (fun i j => u.im+j ≠ 0 →
      val U V i j = Q q t n k (u+C.mk i j)*mean q (u+C.mk i j))) :
    norm U V x y*t^4 ≤ (2^64*36000*r*90^(n+k)*M)^2 := by
  have e := square ht
  have l := nearby (by grind) a
  have b := (p.sq.add s.sq).mul (Cont.const (t^4))
  by_cases g : (2^64*36000*r*90^(n+k)*M)^2 < norm U V x y*t^4
  · obtain ⟨i,j,hj,w,v,z⟩ := Near.avoid ((b.lower g).and (l.and eq)) u.im
    have c := h.jSquare ht small v split hj
    rw [←z hj] at c
    exact False.elim ((not_lt_of_ge c) w)
  grind

theorem Reference.qSquare (h : Reference q r M) (ht : 0 < t)
    (s : mag u ≤ 90*t^2) (n k : Nat) :
    sqn (Q q t n k u) ≤ (90^(n+k))^2 := by
  have v := powWeak (magNN _) (h.qbound ht s n k) 2
  rw [magSq] at v
  exact v

#print axioms Reference.extend

end Bridge
