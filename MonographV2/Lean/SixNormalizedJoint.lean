import JointBoxResidual
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
open Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 500000

variable {m n : ℕ}

theorem normalized_pack_left (p:Fin m→ℝ) (w:Fin n→ℝ) (i:Fin m):
    pack p w (Fin.castAdd n i)=p i:=congrFun (left_pack p w) i

theorem normalized_pack_right (p:Fin m→ℝ) (w:Fin n→ℝ) (i:Fin n):
    pack p w (Fin.natAdd m i)=w i:=congrFun (right_pack p w) i

def normalizedJointStep (B:Matrix (Fin n) (Fin n) ℝ) (r:Fin n→ℝ)
    (f:Join (m:=m) (n:=n)→Fin n→ℝ)
    (req:Join (m:=m) (n:=n)→Fin m→ℝ)
    (v:Join (m:=m) (n:=n)):Join (m:=m) (n:=n):=
  pack (req v) (fun i=>rightPart (m:=m) (n:=n) v i-(B.mulVec (f v)) i/r i)

theorem normalizedJointStep_continuous (B:Matrix (Fin n) (Fin n) ℝ) (r:Fin n→ℝ)
    (f:Join (m:=m) (n:=n)→Fin n→ℝ)
    (req:Join (m:=m) (n:=n)→Fin m→ℝ)
    (hf:∀ j,Continuous (fun v=>f v j)) (hreq:Continuous req):
    Continuous (normalizedJointStep B r f req):=by
  apply continuous_pi
  intro j
  refine @Fin.addCases m n (fun j=>Continuous (fun v=>normalizedJointStep B r f req v j)) ?_ ?_ j
  · intro i
    simpa only [normalizedJointStep,normalized_pack_left,Function.comp_def] using (continuous_apply i).comp hreq
  · intro i
    simp only [normalizedJointStep,normalized_pack_right,rightPart]
    change Continuous (fun v:Join (m:=m) (n:=n)=>v (Fin.natAdd m i)-
      (∑ j:Fin n,B i j*f v j)/r i)
    exact (continuous_apply (Fin.natAdd m i)).sub ((continuous_finsetSum Finset.univ
      (f:=fun j v=>B i j*f v j) fun j _=>continuous_const.mul (hf j)).div_const _)

/-- The simultaneous rectangular Brouwer argument, abstracted from the
original six circuit so that no literal graph or matrix can reduce. -/
theorem normalized_joint_residual_root (B:Matrix (Fin n) (Fin n) ℝ)
    (hB:Function.Injective B.mulVec) (r:Fin n→ℝ) (hr:∀ i,0<r i)
    (f:Join (m:=m) (n:=n)→Fin n→ℝ)
    (req:Join (m:=m) (n:=n)→Fin m→ℝ)
    (hf:∀ j,Continuous (fun v=>f v j)) (hreqcont:Continuous req)
    (hreq:∀ v:Join (m:=m) (n:=n),(∀ j,|v j|≤1)→∀ i,|req v i|≤1)
    (hrows:∀ v:Join (m:=m) (n:=n),(∀ j,|v j|≤1)→∀ i:Fin n,
      |(B.mulVec (f v)) i-r i*rightPart (m:=m) (n:=n) v i|<r i):
    ∃ v:Join (m:=m) (n:=n),(∀ j,|v j|≤1)∧leftPart (m:=m) (n:=n) v=req v∧f v=0:=by
  let lo:Join (m:=m) (n:=n):=fun _=>-1
  let hi:Join (m:=m) (n:=n):=fun _=>1
  have hbox:∀ i,lo i<hi i:=by intro i;norm_num [lo,hi]
  have hscalar (x y t:ℝ) (ht:0<t):x-y/t= -(y-t*x)/t:=by
    field_simp [ht.ne'];ring
  have hmap:MapsTo (normalizedJointStep B r f req) (RealBox lo hi) (RealBox lo hi):=by
    intro v hv
    have hv':∀ j,|v j|≤1:=fun j=>abs_le.mpr ⟨hv.1 j,hv.2 j⟩
    have hbound : ∀ j,|normalizedJointStep B r f req v j|≤1:=by
      intro j
      refine @Fin.addCases m n (fun j=>|normalizedJointStep B r f req v j|≤1) ?_ ?_ j
      · intro i
        rw [normalizedJointStep,normalized_pack_left]
        exact hreq v hv' i
      · intro i
        rw [normalizedJointStep,normalized_pack_right,hscalar _ _ _ (hr i),
          abs_div,abs_neg,abs_of_pos (hr i)]
        exact ((div_lt_iff₀ (hr i)).mpr (by simpa only [one_mul] using hrows v hv' i)).le
    exact ⟨fun j=>(abs_le.mp (hbound j)).1,fun j=>(abs_le.mp (hbound j)).2⟩
  obtain ⟨v,hv,hfix⟩:=interval_box_fixed_point hbox (normalizedJointStep B r f req)
    (normalizedJointStep_continuous B r f req hf hreqcont) hmap
  have hleft:=congrArg (@leftPart m n) hfix
  rw [normalizedJointStep,left_pack] at hleft
  have hright:=congrArg (@rightPart m n) hfix
  rw [normalizedJointStep,right_pack] at hright
  have hb:B.mulVec (f v)=0:=by
    funext i
    have h:=congrFun hright i
    change rightPart (m:=m) (n:=n) v i-(B.mulVec (f v)) i/r i=rightPart (m:=m) (n:=n) v i at h
    exact (div_eq_zero_iff.mp (sub_eq_self.mp h)).resolve_right (hr i).ne'
  exact ⟨v,fun j=>abs_le.mpr ⟨hv.1 j,hv.2 j⟩,hleft.symm,hB (by simpa using hb)⟩

#print axioms normalized_joint_residual_root
end
end ChapterSixVolume
