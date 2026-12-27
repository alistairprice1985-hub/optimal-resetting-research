import FixedLocalLong

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

open Optical.Taper.Fixed Set Filter Topology
variable {B Z A r:ℝ} {f w v:ℝ→ℝ} {qs:List ℝ}

theorem criticalOfList (len:qs.length=n) (nd:qs.Nodup) (h:∀r∈qs,StrictAt f r) :
    CriticalRates f n:=by
  obtain ⟨u,j,p⟩:=sortRates nd
  have q:=j.length_eq.trans len
  let s:ℕ→ℝ:=fun i=>if l:i<u.length then u[i] else 0
  have v (i:ℕ) (t:i<u.length):s i=u[i]:=dif_pos t
  have a (i:ℕ) (t:i<n) : StrictAt f (s i):=by
    rw [v i (by omega)]
    exact h _ (j.mem_iff.mp (List.getElem_mem _))
  have w (i j:ℕ) (t:i<j) (l:j<n):s i<s j:=by
    rw [v i (by omega),v j (by omega)]
    exact List.pairwise_iff_getElem.mp p _ _ _ _ t
  refine ⟨s,fun i l=>(a i l).1,?_,?_⟩
  · intro i j t l
    rcases t.eq_or_lt with rfl|b
    · exact le_rfl
    exact (w i j b l).le
  intro i j t l e
  have y:i=j:=by
    by_contra y
    exact (w i j (lt_of_le_of_ne t y) l).ne e
  subst j
  rw [Nat.sub_self,iteratedDeriv_succ,iteratedDeriv_zero]
  exact (a i l).2.2.1

def ClassAt (K b c:ℝ) (lengths:ℝ→ℝ→Prop) (P:(ℝ→ℝ)→ℕ→Prop) (n:ℕ) :=
  ∃d e:ℝ,lengths d e ∧ ∃ (w v z:ℝ→ℝ) (g:Medium w v z b c d e K),P (physicalMean g complete) n

theorem strictLists {lengths:ℝ→ℝ→Prop} (full:lengths L₁ L₂) (o:StrictFixed b c K L₁ L₂ n) :
    ClassAt K b c lengths LocalRates n ∧ ClassAt K b c lengths CriticalRates n:=by
  obtain ⟨w,u,_,_,g,_,l,i,h,_,s,_⟩:=o
  exact ⟨⟨_,_,full,_,_,_,g,l,i,h,fun r p=>⟨(s r p).1.1.le,(s r p).1.2.1.on _⟩⟩,
    ⟨_,_,full,_,_,_,g,criticalOfList i h (fun r p=>(s r p).1)⟩⟩

#print axioms strictLists

end Junction
end RealRestart
