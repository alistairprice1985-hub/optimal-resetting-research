import PositionCapWeighted
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.PositionCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D M L X Y W δ ε ρ u α q : R} {n k p i j N m : Nat}
variable {β μ ω τ l : Nat → R} {F H J : Table R}
open Witness (Abs)
open Backdrop (chunk single)
open Horizon Precision BarrierCap JunctionLink
variable {w₀ w₁ w₂ : R → R} {f:R→R}


theorem cheap [Euclidean R] {U:R→YLow.Jet R} (hc:CompleteUnit R) (hk:1≤K)
    (cut:1024000*s=1) (v:Load L K w₁ U) (pl:0<L) (sl:L≤1)
    (dp:0<D) (cost:L*I w₁ L≤K*D^2) : Good s K D U:=by
  intro t ht
  obtain ⟨μ,ω,N,a,y,q⟩ := massCompact hc hk cut v pl sl ht dp cost
  refine ⟨μ,ω,N,a,y,?_⟩
  have :=mul_pos ht dp
  grind

theorem small (g:Medium w₀ w₁ w₂ b c d e K)
    (dsmall:64*d≤b*c) (esmall:64*e≤b*c) : d≤1 ∧ e≤1:=by
  obtain ⟨bp,cp,eq,_,_⟩:=g.lengths
  have :=mul_le_mul_of_nonneg_right (show b≤1 by grind) (le_of_lt cp)
  grind

theorem assemble [Euclidean R] (hc:CompleteUnit R) (g:Medium w₀ w₁ w₂ b c d e K)
    (xd:0<d) (xe:0<e) (dsmall:64*d≤b*c) (esmall:64*e≤b*c)
    (choice:Alternative b c d e (K*D^2) w₁ w₂) (u:Size K D p j) (dp:0<D)
    (v:Result g hc f) (mp:0<M) (h:1≤2^p*ε) (hn:0<n)
    (a:Listed f M (1+ε) (n+1) l) (lev:∀r,0≤r → M≤f r) (w:Wide l (n+1) (p+4)) :
    ((n+1:Nat):R)≤price R i p j := by
  obtain ⟨roots,level,low⟩:=equalRoots hc g v (τ:=l) (n:=n) (fun i hi=>
    ⟨(a.contacts i (by omega)).1,fun r h=>by
      rw [(a.contacts i (by omega)).2]
      exact lev r h⟩) (fun i j hi hj=>a.ordered hi (by omega))
  obtain ⟨_,_,_,_,_,_,_,_,_,model⟩:=build hc (g.solved hc)
  have hk:=g.bound
  obtain ⟨r,Z,s,G,hr,b₀,z,eq,y,ub,cut,o,base⟩:=Horizon.choose hc hk model roots
  have hz:0<Z:=by grind
  obtain ⟨t,ht,q,f₀,f₁⟩:=arrange u hz ub
  have endp:K*r≤Z^2:=by rw [eq];exact le_refl _
  have pk:0<K:=by grind
  apply le_trans _ (costs (R:=R) i p j).2.1
  apply join hc pk hz o endp a base w _ ht f₁
  rcases choice with cheapArm|⟨a1,a2,s₀,sp,scale,sc⟩
  · obtain ⟨d₁,e₁⟩:=small g dsmall esmall
    apply few model hc hk hr z ht (by rw [←eq];exact q) cut _ o.ladder a v.positive mp h u.nn f₀
    rcases cheapArm with left|right
    · exact Or.inl (cheap hc hk cut model.behind xd d₁ dp left)
    exact Or.inr (cheap hc hk cut model.other xe e₁ dp right)
  obtain ⟨edge,pos,floor,pay⟩:=locate hc g xd xe dsmall esmall a1 a2 roots level low sp scale hn
  have sr:=le_trans (edge 0 hn) (base.range 0 hn).2
  exact weighted hc hk model hr z hz eq o sp sr dp sc ht f₀ base edge level pos floor pay

/-- Dyadic resolution upper bound in the short-arm position regime. -/
theorem upper (hc:CompleteUnit R) (g:Medium w₀ w₁ w₂ b c d e K)
    (bp:0<b) (xd:0<d) (xe:0<e) (dsmall:64*d≤b*c) (esmall:64*e≤b*c)
    (du:d≤W) (eu:e≤W) (cost:64*K*W*d*e≤b*c*(K*D^2))
    (u:Size K D p j) (dp:0<D) (ep:0<ε) (em:ε≤1) (h:1≤2^p*ε)
    (v:Result g hc f) (a:Listed f M (1+ε) n l) (lev:∀r,0≤r → M≤f r) :
    (n:R)≤price R i p j := by
  obtain ⟨metric⟩:=Bridge.metric hc
  letI : Euclidean R:=metric
  by_cases z:n≤2
  · have c:=natCast_le_natCast_of_le (R:=R) _ _ z
    rw [show ((2:Nat):R)=2 from Semiring.natCast_eq_ofNat 2] at c
    exact le_trans c (costs (R:=R) i p j).1
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain ⟨mp,m,y⟩:=heated hc g (fun _ p=>(v.spatial _ (le_of_lt p) _).mpr rfl) a (by omega)
  have w : 14 < 2^(p+3+1)*ε := by rw [show p+3+1=p+4 by omega,Semiring.pow_add];grind
  have wide : Wide l (n+1) (p+4) := BarrierCap.spread hc a y mp ep em w
  have choice:=split hc g bp xd xe du eu cost
  exact assemble hc g xd xe dsmall esmall choice u dp v mp h (by omega) a lev wide

#print axioms upper
end Prism.PositionCap
