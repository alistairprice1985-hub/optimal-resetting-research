import DiskCompact
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {f g : R → R}

def Taylor (f : R → R) (a b : R) :=
  ∃ d, 0 < d ∧ ∃ u : Fn R, Bdd u ∧
    ∀ t, -d < t → t < d → f t = f 0 + t*(a+t*(b+t*u 0 t))

theorem Taylor.exact (h : ∀ t, f t = f 0+t*(a+t*b)) : Taylor f a b :=
  ⟨1,zero_lt_one,_,Bdd.const 0,fun t _ _ => by have := h t; grind⟩

theorem Taylor.const (v : R) : Taylor (fun _ => v) 0 0 := Taylor.exact (by intros; grind)

theorem Taylor.eq (t : Taylor f a b) (h : a=c) (k : b=d) : Taylor f c d := by
  rw [←h,←k]; exact t

theorem Taylor.add (t : Taylor f a b) (u : Taylor g c d) :
    Taylor (fun h => f h + g h) (a+c) (b+d) := by
  obtain ⟨l,p,V,bv,e⟩ := t
  obtain ⟨r,q,W,bw,k⟩ := u
  obtain ⟨δ,h,m,n⟩ := smaller p q
  refine ⟨δ,h,_,bv.add bw,?_⟩
  intro s x y
  dsimp only
  rw [e s (by grind) (by grind),k s (by grind) (by grind)]
  grind

theorem Taylor.mul (t : Taylor f a b) (u : Taylor g c d) :
    Taylor (fun h => f h*g h) (a*g 0+f 0*c) (b*g 0+a*c+f 0*d) := by
  obtain ⟨l,p,V,bv,e⟩ := t
  obtain ⟨r,q,W,bw,k⟩ := u
  obtain ⟨δ,h,m,n⟩ := smaller p q
  have vp := (Bdd.const b).add (Bdd.rate.mul bv)
  have wp := (Bdd.const d).add (Bdd.rate.mul bw)
  have tq := ((bv.mul (Bdd.const (g 0))).add ((Bdd.const (f 0)).mul bw)).add
    ((vp.mul ((Bdd.const c).add (Bdd.rate.mul wp))).add ((Bdd.const a).mul wp))
  refine ⟨δ,h,_,tq,?_⟩
  intro s x y
  dsimp only
  rw [e s (by grind) (by grind),k s (by grind) (by grind)]
  grind

theorem Taylor.sq (t : Taylor f a b) :
    Taylor (fun h => (f h)^2) (2*f 0*a) (2*f 0*b+a^2) := by
  have e : (fun h => (f h)^2) = fun h => f h*f h := by funext u; grind
  rw [e]
  exact (t.mul t).eq (by grind) (by grind)

/-- At a local maximum the quadratic coefficient cannot be positive.
    Opposite steps eliminate the linear coefficient exactly. -/
theorem Taylor.maximum (t : Taylor f a b) (p : 0 < c)
    (maxi : ∀ s, -c < s → s < c → f s ≤ f 0) : b ≤ 0 := by
  by_cases k : 0 < b
  · obtain ⟨l,q,V,bv,e⟩ := t
    obtain ⟨d,hd,h⟩ := keepsign k (t:=(0:R)) (le_refl _) zero_le_one bv
    obtain ⟨δ,pδ,j,r⟩ := smaller q p
    obtain ⟨s,hs,sd,sm⟩ := smaller hd pδ
    have plus := h s (by grind) sd
    have minus := h (-s) (by grind) (by grind)
    have w := mul_pos (mul_pos hs hs) plus
    have z := mul_pos (mul_pos hs hs) minus
    have i := maxi s (by grind) (by grind)
    have m := maxi (-s) (by grind) (by grind)
    rw [e _ (by grind) (by grind)] at i m
    grind
  grind

#print axioms Taylor.maximum

end DiskProof
