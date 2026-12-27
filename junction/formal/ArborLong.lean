import ArborModel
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

open Bridge DiskProof Witness
variable {m S : Table R} {W : Tree R} [Euclidean R] {F₀ : Map R}

theorem mainLong (p : Problem W c b d e s K m) (hc : CompleteUnit R)
    (hk : 1≤K) (l : Allowed d K k) (h : ((k+13:Nat):R)≤A*D)
    (mode : Mode d (K⁻¹*a^2) W.back)
    (u : MainData m F₀ K Z a A n k) : LongData m n K Z A D := by
  obtain ⟨E,L,y,j,g,t,r,q,v⟩ := u.data
  have z := Moments.power_pos j.scale.1 2
  have x := mul_pos (inverseScale hk).1 z
  obtain ⟨X,i,w⟩ := mode.peak hc x p.graph.back.floor
  obtain ⟨T⟩ := p.graph.family hc
  obtain ⟨Y,low⟩ := p.low hc hk T n (Or.inl (mode.up (lowScale hk p.cutoff (Or.inl g))))
  have b1 := capX hk z (Or.inl g) l i.inside.2 w
  exact ⟨a,s,c,Y,T.moment,F₀,k+13,h,low,
    Or.inl ⟨E,L,1+X,y,j,g,t,r,T.ladder hc _,q,v,T.directProbe hc z hk p.length i _,b1⟩⟩

theorem sideLong (p : Problem W c b d e s K m) (hc : CompleteUnit R)
    (hk : 1≤K) (l : Allowed e K k) (h : ((k+13:Nat):R)≤A*D)
    (mode : Mode e (K⁻¹*a^2) W.side)
    (u : RemoteData m S F₀ K Z a A e W.side n k) : LongData m n K Z A D := by
  obtain ⟨E,L,H,B,α,β,y,U,P,j,g,t,r⟩ := u.data
  have z := Moments.power_pos j.scale.1 2
  have x := mul_pos (inverseScale hk).1 z
  obtain ⟨X,i,w⟩ := mode.peak hc x p.graph.side.floor
  obtain ⟨T⟩ := p.graph.family hc
  obtain ⟨Y,low⟩ := p.low hc hk T n (Or.inr (mode.up (lowScale hk p.cutoff (Or.inr t.sigma))))
  have b1 := capX hk z (Or.inr t.sigma) l i.inside.2 w
  exact ⟨a,s,c,Y,T.moment,F₀,k+13,h,low,
    Or.inr ⟨S,u.path,E,L,X,H,B,α,β,y,U,P,j,g,t.sample hc hk p.graph.side z i,by grind,r⟩⟩

def SlowInput (m : Table R) (n : Nat) (K Z A D : R) :=
  ∃ (W : Tree R) (c b d e s a : R) (F : Map R) (k : Nat),
    Problem W c b d e s K m ∧ ((k+13:Nat):R)≤A*D ∧
    ((Mode d (K⁻¹*a^2) W.back ∧ Allowed d K k ∧ MainData m F K Z a A n k) ∨
      (Mode e (K⁻¹*a^2) W.side ∧ Allowed e K k ∧ ∃ S, RemoteData m S F K Z a A e W.side n k))

theorem SlowInput.reduce (u : SlowInput m n K Z A D) (hc : CompleteUnit R) (hk : 1≤K) :
    LongData m n K Z A D := by
  obtain ⟨W,c,b,d,e,s,a,F,k,p,h,v⟩ := u
  rcases v with ⟨t,l,y⟩|⟨t,l,S,y⟩
  · exact mainLong p hc hk l h t y
  exact sideLong p hc hk l h t y

#print axioms SlowInput.reduce

end Arbor
