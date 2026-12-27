import Switch
import PaidKnots
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

open FiniteChain SerialGraph

def speedup (s : R) (H : Mat R) : Mat R := fun i j t => s * H i j t

theorem actionSpeed (s : R) (H : Mat R) (t : R) (xs : List Nat) (v : Nat → R) (i : Nat) :
    act xs (fun u j => speedup s H u j t) v i =
    s * act xs (fun u j => H u j t) v i := by
  unfold act speedup
  rw [←FirstStep.scale]
  apply congrTotal; intros; grind

theorem physicalSpeed {s : R} (sp : 0<s) (ok : Physical H xs p t) :
    Physical (speedup s H) xs p t := by
  obtain ⟨⟨off,v,sol⟩,row,mass⟩ := ok
  refine ⟨⟨?_,v,?_⟩,?_,mass⟩
  · intro i hi j hj ne
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt sp) (off _ hi _ hj ne)
  · intro i hi
    rw [actionSpeed]
    exact ⟨(sol i hi).1,mul_pos sp (sol i hi).2⟩
  intro i hi; rw [actionSpeed]; exact mul_nonneg (le_of_lt sp) (row i hi)

theorem readySpeed {s : R} (sp : 0<s) (ok : Ready H xs p n) :
    Ready (speedup s H) xs p n :=
  ⟨ok.length,ok.distinct,fun i j => (Degree.Good.const s).mul (ok.smoothH i j),
   ok.smoothP,ok.norm,fun _ l u => physicalSpeed sp (ok.valid _ l u),ok.full⟩

theorem meanSpeed {s : R} (sp : 0<s) (ok : Physical H xs p t) (nd : xs.Nodup)
    (norm : normalized p xs) (rp : 0≤r) :
    s*mean (speedup s H) xs p t (s*r) = mean H xs p t r := by
  obtain ⟨v,avg,sol⟩ := (physicalSpeed sp ok).sol nd norm (mul_nonneg (le_of_lt sp) rp)
  apply ((ok.uniqueMean nd norm rp).2 _).mp
  refine ⟨fun i => s*v i,?_,?_⟩
  · rw [←avg,←FirstStep.scale]
    apply congrTotal; intros; grind
  intro i hi
  have j : total xs (fun k => s*v k * L H i k t r) =
      total xs (fun k => v k * L (speedup s H) i k t (s*r)) := by
    apply congrTotal; intro k _
    unfold L speedup; grind
  rw [j,sol i hi]; grind

theorem priceSpeed {s : R} (sp : 0<s) (ok : Physical H xs p t) (nd : xs.Nodup)
    (norm : normalized p xs) (c : R) (rp : 0≤r) :
    s*withDelay (speedup s H) xs p t c (s*r) = withDelay H xs p t (s*c) r := by
  rw [withDelay_eq,withDelay_eq,←meanSpeed sp ok nd norm rp]
  grind

theorem equivalent {s : R} (sp : 0<s) (ok : Physical H xs p t) (nd : xs.Nodup)
    (norm : normalized p xs) (c : R) (rp : 0≤r) :
    Min (withDelay (speedup s H) xs p t) c (s*r) ↔ Sharp.Minimizes (withDelay H xs p t (s*c)) r := by
  constructor
  · intro v
    refine ⟨rp,?_⟩
    intro y yl
    rw [←priceSpeed sp ok nd norm c rp,←priceSpeed sp ok nd norm c yl]
    exact mul_le_mul_of_nonneg_left (v.best _ (mul_nonneg (le_of_lt sp) yl)) (le_of_lt sp)
  intro w
  refine ⟨mul_nonneg (le_of_lt sp) rp,?_⟩
  intro y yl
  let z := y/s
  have e : s*z=y := by have := Critical.denom (x:=y) sp; unfold z; grind
  have zp : 0≤z := by apply (mul_le_mul_iff_of_pos_left sp).mp; grind
  apply (mul_le_mul_iff_of_pos_left sp).mp
  rw [←e,priceSpeed sp ok nd norm c rp,priceSpeed sp ok nd norm c zp]
  exact w.2 z zp

#print axioms equivalent
end Switch
