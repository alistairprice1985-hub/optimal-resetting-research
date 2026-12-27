import CorrectUnit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Vol Short.Taylor
namespace Reference
variable {b : R}
variable {N S O H : R → R → R} {P X Y U : R → Jet R}
theorem centered (hc : CompleteUnit R)
    {d : Density 1 (fun _ => (1:R))} {s : Density b (fun _ => (1:R))}
    (p : Path b b (Short.RI.kernel hc d) (Short.RI.kernel hc s) N S O H)
    (z : Matches b b N S H P X Y U) :
    ∃ W A, Lens b b P Y X U W A 1 ∧ 12*A 1=1 ∧ 360*A 2=1 ∧
      (Y 0).v=b ∧ 12*(Y 0).d=1 := by
  have h : 2*b=1 := by have := p.length;grind
  have b2 : 4*b^2=1 := by rw [show 4*b^2=(2*b)^2 by grind,h];grind
  have b3 : 8*b^3=1 := by rw [show 8*b^3=(2*b)^3 by grind,h];grind
  have b5 : 32*b^5=1 := by rw [show 32*b^5=(2*b)^5 by grind,h];grind
  have hb := p.last
  have x : Inside 1 b := ⟨le_of_lt hb,by grind⟩
  have y := endpoint (le_of_lt hb)
  let l := coeff (Short.RI.kernel hc d).op (mono 1) b
  let r := coeff (Short.RI.kernel hc s).op (mono 1) b
  have l0 : l 0=b := sinInit _ _
  have r0 : r 0=b := sinInit _ _
  obtain ⟨lc,ls,lt⟩ := unitJets hc d x
  obtain ⟨_,rs,rt⟩ := unitJets hc s y
  change 6*l 1=b^3 at ls
  change 6*r 1=b^3 at rs
  change 120*l 2=b^5 at lt
  change 120*r 2=b^5 at rt
  have l1 : 48*l 1=1 := by grind
  have r1 : 48*r 1=1 := by grind
  have l2 : 3840*l 2=1 := by grind
  have r2 : 3840*r 2=1 := by grind
  obtain ⟨W,e,k,w⟩ := buildProduct hc (p.full.sin.entire x) (p.suffix.sin.entire y)
    (show (0:R)<4 by grind) (p.full.sin.represent hc p.full.cos x) (p.suffix.sin.represent hc p.suffix.cos y)
  let A := fun i => 4*con l r i
  have a0 : A 0=1 := by unfold A;rw [con,l0,r0];grind
  have a1 : 12*A 1=1 := by
    have h1 : (2*b)*(48*r 1)=1 := by rw [h,r1];grind
    have h2 : (2*b)*(48*l 1)=1 := by rw [h,l1];grind
    simp only [A,con,shift,l0,r0];grind
  have a2 : 360*A 2=1 := by
    have h1 : (2*b)*(3840*r 2)=1 := by rw [h,r2];grind
    have h2 : (2*b)*(3840*l 2)=1 := by rw [h,l2];grind
    have h3 : (48*l 1)*(48*r 1)=1 := by rw [l1,r1];grind
    simp only [A,con,shift,l0,r0];grind
  obtain ⟨i,j,m,n,_,_⟩ := Short.Angle.initial hc p z
  have g : 12*(Y 0).d=1 := by
    rw [n]
    change 12*(Short.Angle.cosine (Short.RI.kernel hc d) b*b+r 1)=1
    have := congrArg (fun x => x*b) lc
    dsimp only at this
    grind
  have t : 6*(X 0).d=1 := by
    rw [j,(unitJets hc d (endpoint zero_le_one)).2.1];grind
  obtain ⟨u,v⟩ := fastBoth hc p z
  have a : (12*A 1)*(2*b)=1 := by rw [a1,h];grind
  refine ⟨W,A,⟨⟨hb,hb,zero_lt_one,z.mean,z.factors.v,z.factors.s,i,?_,e,k,a0,by grind⟩,
    z.factors.w,v,u,by rw [i];grind,by rw [m];grind,by grind,p.length,Or.inl rfl,by grind,by grind⟩,
    a1,a2,m,g⟩
  intro r q
  rw [(z.identify r q).2.2.2,w r q,show b*b*(4*(S r b*H r b))=(4*b^2)*(S r b*H r b) by grind,b2]
  grind
#print axioms centered
end Reference
end Correct
