import BarrierCapFinal
import Robust
import StoppedMain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI Arbor Prism.JunctionLink
namespace BarrierLink
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {b c d e r L B K M q ε : R} {n k j : Nat}
variable {f w₀ w₁ w₂ : R → R} {s : Nat → R} {hc : CompleteUnit R}

theorem accepts (a : Robust.Selected n q f) (i : 1≤n) :
    ∃ s:Nat → R, BarrierCap.Listed f (f (s 0)) q n s := by
  obtain ⟨s,u,v⟩:=a
  have h:=u 0 i
  have eq (k) (j : k<n) : f (s k)=f (s 0) :=
    le_antisymm ((u k j).2 _ h.1) (h.2 _ (u k j).1)
  refine ⟨s,fun _ l=>h.2 _ (le_of_lt l),fun k j=>⟨(u k j).1,eq k j⟩,?_⟩
  intro k j
  obtain ⟨_,x,l,r,t⟩:=v k (k+1) (Nat.lt_succ_self _) j
  rw [eq k (by omega)] at t
  exact ⟨_,l,r,le_of_lt t⟩

def Realizes (hc : CompleteUnit R) (d e K q : R) (n : Nat) :=
  ∃ b c w, ∃ m : Medium (fun _=>1) w w b c d e K, ∃ f,
    Result m hc f ∧ Robust.Selected n q f ∧
    (∃ s:Nat → R,BarrierCap.Listed f (f (s 0)) q n s) ∧
    ∃ Q : R → R → Occ.Obs R → R, ∀ r,0≤r →
      Stopped.PositiveLaw (fun _=>1) w w b c d e r (Q r) ∧ Occ.Expected (Q r) (f r)

theorem lower (hc : CompleteUnit R) (lo : 0≤L) (hi : L≤1)
    (left : L≤d) (right : L≤e) (kp : 1≤K) (v : 2≤q) :
    ∃ n:Nat,1≤n ∧ 1+K*L^2≤q^(55*n) ∧ Realizes hc d e K q n := by
  obtain ⟨b,c,_,_,n,u,i,w,f,⟨m,p⟩,t,_⟩:=Robust.large hc lo hi left right kp v
  obtain ⟨Q,k⟩:=Stopped.family hc m
  refine ⟨n,u,i,b,c,w,m,f,p,t,accepts t u,Q,?_⟩
  intro r l
  exact ⟨(k _ l).1,(p.occupation _ l _ (k _ l).1.toLaw _).mpr rfl⟩

def UpperCount (hc : CompleteUnit R) (d e K q : R) (m : Nat) :=
  ∀ {b c:R} {w₀ w₁ w₂:R → R} (g : Medium w₀ w₁ w₂ b c d e K) {f},Result g hc f →
    ∀ {M n s},BarrierCap.Listed f M q n s → n≤m

theorem upper (hc : CompleteUnit R) (pd : 0<d) (pe : 0<e) (sel : L=1 ∨ L=d ∨ L=e)
    (qt : 2≤q) (budget : K*L^2≤q^k) : UpperCount hc d e K q (k+24) :=
  by
  intro b c u₁ v w g f p M n s o
  exact BarrierCap.robust hc g pd pe sel
    (fun _ u=>(p.spatial _ (le_of_lt u) _).mpr rfl) o qt budget

theorem fine (hc : CompleteUnit R) (pd : 0<d) (pe : 0<e) (sel : L=1 ∨ L=d ∨ L=e)
    (ep : 0<ε) (u : ε≤1) (left : 1≤2^k*ε) (right : K*L^2≤2^j*ε) :
    UpperCount hc d e K (1+ε) (2+4*(j+22)*(k+4)) :=
  by
  intro b c u₁ v w g f p M n s o
  exact BarrierCap.smallBarriers hc g pd pe sel
    (fun _ h=>(p.spatial _ (le_of_lt h) _).mpr rfl) o ep u left right

#print axioms lower
#print axioms upper
#print axioms fine
end BarrierLink

