import SwitchDirection
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}

namespace Path
variable {t K L δ : R} {as bs : List R}

variable {F G J U W : FieldFn R}

variable {κ : R} {p q : Nat → R}

variable {w : Law R} {f : (Nat → R) → R → R}


variable {Z : FieldFn R} {cs ds : List R}

theorem witness (g : Curve κ as p w (peak xs τ H) G Z t) (top : t≤1)
    (plan : Plan H τ (fun _ => True) 0 xs) (tp : 0<τ) (a : mass xs≤1)
    (h : 0≤H) (q : ∀ j∈xs, Local G t j) (hc : CompleteUnit R) :
    ∃ X, Cube X ∧ Schedule (realCost (full κ as) t (blend p w t X)) (costs xs) (fun _ => True) := by
  have nd := plan.info.2.2
  have r := robustReady (ys:=[]) (V:=gauge t Z) plan (by simp [ValidList]) nd
    a h (fitsCurve g tp top) q
  obtain ⟨X,v,e⟩ := r.select hc nd (fun _ cp => g.compact hc cp)
  have m := r.schedule (by simp) v e (g.rev v)
  exact ⟨X,v,transfer g.bias.l m⟩

theorem positiveWitness (g : Curve κ as p w (peak xs τ H) G Z t) (top : t≤1)
    (tp : 0<τ) (l : Cube X) (cp : 0<c) (rp : 0≤r)
    (u : 0<peak xs τ H X τ-c*τ+t*G t X τ)
    (o : Min (realCost (full κ as) t (blend p w t X)) c r) : 0<r := by
  have p0 := g.bias.l
  have high : 0<gauge t Z X c τ := by
    apply (mul_lt_mul_iff_of_pos_right (gaugeP p0 cp (le_of_lt tp))).mp
    rw [(fitsCurve g tp top).eq _ l _ cp _ (le_of_lt tp)]
    grind
  by_cases e : r=0
  · subst r
    have a := o.best (t*τ) (le_of_lt (mul_pos p0 tp))
    have b : gauge t Z X c τ ≤ gauge t Z X c 0 := by
      apply (g.rev l c cp τ 0 (le_of_lt tp) (le_refl _)).mpr
      dsimp only; rw [show t*0=0 by grind]; exact a
    rw [g.gaugeZero l cp] at b; grind
  grind

theorem prescribe (hc : CompleteUnit R) (b : 0<B) (bd : ∀ c∈costs xs, c≤B)
    (plan : Plan H τ (fun _ => True) 0 xs) (q : H=extra z B τ)
    (tp : 0<τ) (sm : 1000*(mass xs+H)≤1) :
    ∃ (as : List R) (t : R) (p : Nat → R),
      as.length=2*(costs xs).length+1+z.toNat ∧ Biased as t ∧ Positive as p ∧
      Wins (realCost as t p) z (costs xs) := by
  obtain ⟨κ,k,l,_⟩ := smaller tp tp
  obtain ⟨v,h,d⟩ := plan.info
  have lo (i : Site R) (m : i∈xs) := (h i m).1
  have hn : 0≤H := by rw [q]; exact extraNN z b tp
  have tan := tangents k l z lo (H:=H) (by intro hz; rw [q,hz]; rfl)
  obtain ⟨p,w,G,Z,g,f⟩ := curve k (faster z l lo) tan
  obtain ⟨δ,dp,e⟩ := ((f.and (localGrid plan g)).and
      ((onTop v g tp b).and (.small (show (0:R)<1 by grind))))
  obtain ⟨t,y,tr,_⟩ := smaller dp dp
  obtain ⟨⟨m,q0⟩,s,top⟩ := e t y tr
  obtain ⟨X,u,a⟩ := witness m (le_of_lt top) plan tp (by grind) hn q0 hc
  have pl := m.launch _ u
  have pv := m.bias
  have n : (full κ (scales z τ xs)).length=2*(costs xs).length+1+z.toNat := by
    rw [count]; simp [costs]
  have sz : ((ks (full κ (scales z τ xs)).length).length-1)/2=(costs xs).length := by
    rw [length,n]; cases z <;> simp <;> omega
  have win := physicalRealizes hc (fun _ _ => Good.const _) (distinct _)
    (fun _ => Good.const _) pl.norm (scaledPhysical pv pl) sz a
  refine ⟨_,_,_,n,pv,pl,win,?_⟩
  intro hz c cm r o
  have cp : 0<c := by
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp cm
    exact (v _ m).cp
  apply positiveWitness m (le_of_lt top) tp u cp o.nonneg _ o
  rw [q,hz]; exact s X u c cp (bd _ cm)

#print axioms prescribe
end Path
end Switch.Design
