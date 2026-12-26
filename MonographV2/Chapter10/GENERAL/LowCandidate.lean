import LowOpen
namespace MF01.General
open Polynomial Filter Set
open scoped Topology
open MF01.FourBoundary
noncomputable section
def lowCandidate3 (r:Five):P := altD3 r.1 r.2.1
def lowCandidate4 (F:P) (m:ℕ) (r:Five):P :=
  altD4 ((recoverAt m F 3).coeff 6) ((recoverAt m F 3).coeff 5) r.2.2.1 r.2.2.2.1 r.2.2.2.2
theorem lowCandidate3_base (u d:ℕ→ℕ→ℝ) :
    lowCandidate3 (lowRaw u d)=gateD u d 0 := by rw [gate3_D]; rfl
theorem lowCandidate4_base (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F) (hm:4≤m) :
    lowCandidate4 F m (lowRaw u d)=gateD u d 1 := by
  obtain ⟨_,h6,h5,_⟩ := gate3_coefficients u d m F h (by omega)
  unfold lowCandidate4
  rw [h6,h5,gate4_D]
  unfold lowRaw altD4 fourthF fourthG
  dsimp only
  ring_nf
theorem lowCandidate3_valid (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F)
    (hm:3≤m) (r:Five) (hr:-2*r.1*r.2.1=lowAlpha F m) :
    lowCandidate3 r∈canonicalSpace u d 1 ∧ (lowCandidate3 r).coeff 0=0 ∧
      recoverAt m F 3-(recoverAt m F 2)^2+(lowCandidate3 r)^2∈canonicalSpace u d 2 := by
  have ha:=gate3_alpha u d m F h hm
  change lowAlpha F m=-2*lowS d*lowT d at ha
  have Hd:=altD3_delta u d r.1 r.2.1 (hr.trans ha)
  change (lowCandidate3 r)^2-(gateD u d 0)^2∈_ at Hd
  have hR:recoverAt m F 3-(recoverAt m F 2)^2+(gateD u d 0)^2∈canonicalSpace u d 2 :=
    (recovered_remainder u d m F h 3 (by decide) hm).2
  refine ⟨?_,by simp [lowCandidate3,altD3,coeff_X_pow],?_⟩
  · refine ⟨0,![r.2.1,r.1],?_⟩
    rw [Fin.sum_univ_two]
    simp [lowCandidate3,altD3,canonicalFlag,add_comm]
  · convert canonicalSpace_add hR Hd using 1
    ring
theorem lowCandidate4_valid (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F)
    (hm:4≤m) (r:Five) (hr:chart r=lowData F m) :
    lowCandidate4 F m r∈canonicalSpace u d 2 ∧ (lowCandidate4 F m r).coeff 0=0 ∧
      recoverAt m F 4-(recoverAt m F 3)^2+(lowCandidate4 F m r)^2∈canonicalSpace u d 3 := by
  rcases r with ⟨s,t,e,a,b⟩
  refine ⟨?_,by simp [lowCandidate4,altD4,coeff_X_pow],?_⟩
  · refine ⟨0,![b+e*(recoverAt m F 3).coeff 5/2,a+e*(recoverAt m F 3).coeff 6/2,e],?_⟩
    rw [Fin.sum_univ_three]
    simp [lowCandidate4,altD4,canonicalFlag]
    ring
  · exact altD4_remainder u d m F h hm s t e a b hr
variable {P₀:Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
omit [NormedSpace ℝ P₀] in
theorem lowCandidate3_continuousOn {r:P₀→Five} {U:Set P₀} (hr:ContinuousOn r U) (n:ℕ) :
    ContinuousOn (fun q=>(lowCandidate3 (r q)).coeff n) U := by
  simp only [lowCandidate3,altD3,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  exact (hr.fst.mul continuousOn_const).add (hr.snd.fst.mul continuousOn_const)
theorem lowCandidate4_continuousOn {F:P₀→P} (hF:CoeffSmooth F) (m:ℕ)
    {r:P₀→Five} {U:Set P₀} (hr:ContinuousOn r U) (n:ℕ) :
    ContinuousOn (fun q=>(lowCandidate4 (F q) m (r q)).coeff n) U := by
  have hA:=((recoverAt_smooth hF m 3) 6).continuous.continuousOn (s:=U)
  have hB:=((recoverAt_smooth hF m 3) 5).continuous.continuousOn (s:=U)
  simp only [lowCandidate4,altD4,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  exact ((hr.snd.snd.fst.mul continuousOn_const).add
    ((hr.snd.snd.snd.fst.add ((hr.snd.snd.fst.mul hA).div_const 2)).mul continuousOn_const)).add
    ((hr.snd.snd.snd.snd.add ((hr.snd.snd.fst.mul hB).div_const 2)).mul continuousOn_const)
#print axioms lowCandidate3_valid
#print axioms lowCandidate4_valid
#print axioms lowCandidate4_continuousOn
end
end MF01.General
