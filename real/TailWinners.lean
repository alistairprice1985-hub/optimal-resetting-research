import FixedLocalOrder
import FixedFrontLaw
import TailJoint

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


/-- Distinct strict positive minima each beating a zero rate. -/
def Winners (f:ℝ→ℝ) (m:ℕ) := ∃ qs:List ℝ,qs.length=m ∧ qs.Nodup ∧
  ∀ r∈qs,StrictAt f r ∧ f r<f 0

theorem toTail (wins:Winners f n) : TailRates f n:=by
  obtain ⟨qs,len,nd,h⟩:=wins
  obtain ⟨u,j,p⟩:=sortRates nd
  have q:=j.length_eq.trans len
  let s:ℕ→ℝ:=fun i=>if l:i<u.length then u[i] else 0
  have v (i:ℕ) (t:i<u.length):s i=u[i]:=dif_pos t
  have a (i:ℕ) (t:i<n) : StrictAt f (s i):=by
    rw [v i (by omega)]
    exact (h _ (j.mem_iff.mp (List.getElem_mem _))).1
  have w (i j:ℕ) (t:i<j) (l:j<n):s i<s j:=by
    rw [v i (by omega),v j (by omega)]
    exact List.pairwise_iff_getElem.mp p _ _ _ _ t
  refine ⟨s,?_,?_⟩
  case refine_2 =>
    intro i l
    refine ⟨s i,(a i l).1,le_rfl,?_⟩
    rw [v i (by omega)]
    exact (h _ (j.mem_iff.mp (List.getElem_mem _))).2.le
  refine ⟨fun i l=>(a i l).1,?_,?_⟩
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


variable {lengths:ℝ→ℝ→Prop}

theorem menuWins (full:lengths L₁ L₂) (mn:1≤m) (p:Menu b c K L₁ L₂ m):
    ClassAt K b c lengths Winners m:=by
  obtain ⟨x,y,Z,B,xp,xy,zp,_,_,h⟩:=p
  obtain ⟨s,len,nd,i⟩:=chooseDistinct xy m
  obtain ⟨w,v,_,_,g,_,f⟩:=h s (by omega) (by omega) i smoothForm
  refine ⟨_,_,full,_,_,_,g,s,len,nd,?_⟩
  intro r a
  obtain ⟨p,t⟩:=strictFloor (f:=physicalMean g complete) (B:=B) (y:=y) zp xp a (i r a).1 (i r a).2
    (fun s i _=>f s (xp.trans i).le)
  refine ⟨p,(mul_lt_mul_iff_right₀ zp).mp ?_⟩
  rw [t]
  have k:=f 0 le_rfl
  exact lt_of_le_of_ne k.1 (fun j=>(xp.trans (i 0 (k.2.mp j)).1).false)

#print axioms toTail
#print axioms menuWins
end Junction
end RealRestart
