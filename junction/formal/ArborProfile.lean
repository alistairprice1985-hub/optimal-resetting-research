import ArborCut
import ArborTransport
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {W : Tree R} {P Q : Nat → Tree R}

def main (c : R) : Tree R := ⟨id,fun x => c+x,fun x => 1+x,fun _ => c⟩
def mainD (R : Type) [Field R] : Tree R :=
  ⟨fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 0⟩
def remote (c : R) : Tree R := ⟨id,fun _ => c,fun _ => c,fun x => c+x⟩
def remoteD (R : Type) [Field R] : Tree R :=
  ⟨fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 1⟩

theorem Current.mainProfile (h : Current c b d e s W P Q N)
    (hc : CompleteUnit R) (hs : 0<s) (j : b+c=1) :
    Profile c b d e s (1+d) W (main c) (mainD R) := by
  have z : 0≤N := Nat.zero_le _
  have c0 := (h.trunk _ z).length
  have b0 := (h.bridge _ z).length
  have d0 := (h.back _ z).length
  refine ⟨root hc hs (h.trunk _ z).floor,ramp hc hs (h.bridge _ z).floor c0,
    ramp hc hs (h.back _ z).floor zero_le_one,flat hc hs (h.side _ z).floor c0,?_,rfl,?_⟩
  · constructor <;> dsimp only [main,mainD,id] <;> grind
  refine ⟨?_,?_,?_,?_⟩ <;> intro x hx <;> dsimp only [sub,minus,main,id] <;>
    have := hx.2 <;> grind

theorem Current.remoteProfile (h : Current c b d e s W P Q N)
    (hc : CompleteUnit R) (hs : 0<s) :
    Profile c b d e s (c+e) W (remote c) (remoteD R) := by
  have z : 0≤N := Nat.zero_le _
  have c0 := (h.trunk _ z).length
  have e0 := (h.side _ z).length
  refine ⟨root hc hs (h.trunk _ z).floor,flat hc hs (h.bridge _ z).floor c0,
    flat hc hs (h.back _ z).floor c0,ramp hc hs (h.side _ z).floor c0,?_,rfl,?_⟩
  · constructor <;> dsimp only [remote,remoteD,id] <;> grind
  refine ⟨?_,?_,?_,?_⟩ <;> intro x hx <;> dsimp only [sub,minus,remote,id] <;>
    have := hx.2 <;> grind

theorem Current.mainLower (h : Current c b d e s W P Q N)
    (hc : CompleteUnit R) (hs : 0<s) (j : b+c=1)
    (q : ∀ i, i≤N → (Q (i+1)).side e=0)
    (peak : ∀ i, i≤N → 1≤(2*s)^(i+1)*(P (i+1)).back d) :
    ∀ i, i≤N → 1≤pw (1+d) s (i+1)*(P (i+1)).back 0 := by
  have d0 := (h.back _ (Nat.zero_le _)).length
  have a := h.transport hc hs (h.mainProfile hc hs j)
    (fun i z t => by
      have := mul_le_mul_of_nonneg_left (peak i z) (show 0≤1+d by grind)
      dsimp only [main,pw] at t
      grind)
    (fun i z _ => by rw [q _ z]; dsimp only [mainD]; grind)
  intro i z
  have m := (a (i+1) (by omega)).2.2.1 0 ⟨le_refl _,d0⟩
  dsimp only [sub,minus,main] at m
  grind

theorem Current.remoteLower (h : Current c b d e s W P Q N)
    (hc : CompleteUnit R) (hs : 0<s)
    (q : ∀ i, i≤N → (Q (i+1)).back d=0)
    (peak : ∀ i, i≤N → 1≤(2*s)^(i+1)*(P (i+1)).side e) :
    ∀ i, i≤N → c≤pw (c+e) s (i+1)*(P (i+1)).back 0 := by
  have d0 := (h.back _ (Nat.zero_le _)).length
  have c0 := (h.trunk _ (Nat.zero_le _)).length
  have e0 := (h.side _ (Nat.zero_le _)).length
  have a := h.transport hc hs (h.remoteProfile hc hs)
    (fun i z _ => by rw [q _ z]; dsimp only [remoteD]; grind)
    (fun i z t => by
      have := mul_le_mul_of_nonneg_left (peak i z) (show 0≤c+e by grind)
      dsimp only [remote,pw] at t
      grind)
  intro i z
  have m := (a (i+1) (by omega)).2.2.1 0 ⟨le_refl _,d0⟩
  dsimp only [sub,minus,remote] at m
  grind

#print axioms Current.remoteLower

end Arbor
