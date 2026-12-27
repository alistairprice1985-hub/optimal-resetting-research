import TaylorPath
import TaylorOffset
import MixInitial
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

variable {b c m n q₁ q₂ K L H : R} {C U V W Z T a q d s : Nat → R}

/-- The first five input series are C_b, S_b, D_b, C_c, S_c.
C is the series for the full path cosine. X denotes the short-arm
mixture in either ordering, with total m and first spectral moment H. -/
theorem fromSeries (hc : CompleteUnit R)
    (pieces : Pieces b c U V W Z T)
    (path : Entire C) (one : C 0=1) (slope : 1 ≤ 24*C 2) (strict : 0 < C 3)
    (ma : ∀ i, 0 ≤ a i) (qa : ∀ i, 0 ≤ q i ∧ q i ≤ q₁)
    (mass : High.Sum a m) (moment : High.Sum (fun i => a i*q i) H)
    (md : ∀ i, 0 ≤ d i) (qd : ∀ i, 0 ≤ s i ∧ s i ≤ q₂)
    (other : ∀ j, Moments.partialSum d j ≤ n)
    (hk : 0 < K) (hm : 0 < m) (cap : 9*K*L^2 ≤ 2)
    (geom : 3*K*H ≤ 3*K*m^2*L-2*m^3) :
    ∃ P Cb Sb Db Cc Sc X Y,
      Realizes (shift C) P ∧ Realizes U Cb ∧ Realizes V Sb ∧
      Realizes W Db ∧ Realizes Z Cc ∧ Realizes T Sc ∧
      (∀ r, 0 ≤ r → Mix.Has a q r (X r)) ∧ (∀ r, 0 ≤ r → Mix.Has d s r (Y r)) ∧
      Unimodal (profile P (through Sb Db Cc Sc) (mul Cb Sc) (mul Sb Sc) X Y) ∧
      Unimodal (profile P (through Sb Db Cc Sc) (mul Cb Sc) (mul Sb Sc) Y X) := by
  obtain ⟨_,P,_,rep,p,_⟩ := offsetMean hc path one slope strict
  obtain ⟨Cb,Sb,Db,Cc,Sc,cb,sb,db,cc,sc,t⟩ := pathProducts hc pieces
  obtain ⟨X,x,mm,hh,xx⟩ := Mix.fromMoments hc ma qa mass moment
  obtain ⟨Y,y,yy⟩ := Mix.Data.realize hc (show Mix.Data d s q₂ n from ⟨md,qd,other⟩)
  have pos : 0 < (X 0).v := by rw [mm]; exact hm
  have g : 3*K*(-(X 0).d) ≤ 3*K*(X 0).v^2*L-2*(X 0).v^3 := by
    rw [mm,hh]; exact geom
  exact ⟨P,Cb,Sb,Db,Cc,Sc,X,Y,rep,cb,sb,db,cc,sc,xx,yy,
    threshold hc p t.s t.v t.w t.vpos x y hk pos cap g,
    reversed hc p t.s t.v t.w t.spos y x hk pos cap g⟩

#print axioms fromSeries
end Short.Taylor
