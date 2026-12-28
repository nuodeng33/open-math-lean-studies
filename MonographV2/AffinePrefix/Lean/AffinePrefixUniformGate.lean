import AffinePrefixNormalized
import AffinePrefixRobust
import Mathlib.Topology.MetricSpace.Pseudo.Pi
namespace StructureCompetition.PrefixFamilies
open Set Filter Topology
noncomputable section
abbrev NR := Fin 8→ℝ
def fromNR (v : NR) (i : ℕ) : ℝ :=
  if h : 3 ≤ i ∧ i ≤ 10 then v ⟨i-3,by omega⟩ else 0
@[fun_prop] theorem fromNR_cont (i : ℕ) : Continuous (fun v:NR=>fromNR v i) := by
  unfold fromNR
  split
  · exact continuous_apply _
  · exact continuous_const
theorem fromNR_zero : fromNR (0:NR)=fun _=>0 := by
  funext i
  unfold fromNR
  split <;> rfl
def qc (v : NR) := 4*normE4 (fromNR v)/normE5 (fromNR v)
def qd (v : NR) := normE3 (fromNR v)/normE5 (fromNR v)
def ce (v : NR) := 4*normY (fromNR v)-qc v-6*qd v
def cf (v : NR) := normL (fromNR v)-qd v
def q4 (v : NR) := 60*(qc v)^2+2400*qd v+400*ce v
def q3 (v : NR) := 8*(qc v)^3+480*qc v*qd v+60*qc v*ce v+400*cf v
def q2 (v : NR) := 24*(qc v)^2*qd v+240*(qd v)^2+60*qc v*cf v-5*(ce v)^2
def q1 (v : NR) := 24*qc v*(qd v)^2-10*ce v*cf v
def q0 (v : NR) := 8*(qd v)^3-5*(cf v)^2
def s4 (v : NR) := 108*q4 v
def s3 (v : NR) := 108*(4*q4 v/6+q3 v)
def s2 (v : NR) := 108*(6*q4 v/36+3*q3 v/6+q2 v)
def s1 (v : NR) := 108*(4*q4 v/216+3*q3 v/36+2*q2 v/6+q1 v)
def s0 (v : NR) := 108*(q4 v/1296+q3 v/216+q2 v/36+q1 v/6+q0 v)
theorem shifted_quartic (v : NR) (b : ℝ) :
    108*(8*(discQuad (qc v) (qd v) (b+1/6))^3-
      5*(discCubic (qc v) (ce v) (cf v) (b+1/6))^2)
    = s4 v*b^4+s3 v*b^3+s2 v*b^2+s1 v*b+s0 v := by
  rw [discQuartic_cancel]
  unfold s4 s3 s2 s1 s0 q4 q3 q2 q1 q0
  ring
theorem ref_gate_values :
    qc 0 = -5/2 ∧ qd 0 = 7/12 ∧ ce 0 = -3 ∧ cf 0 = -1/12 ∧
    s4 0=62100 ∧ s3 0 = -2700 ∧ s2 0=3060 ∧ s1 0 = -80 ∧ s0 0=9 := by
  simp only [qc,qd,ce,cf,s4,s3,s2,s1,s0,q4,q3,q2,q1,q0,fromNR_zero]
  norm_num [normY,normL,normB,normC,normJ6,normE5,normE4,normE3]
set_option maxHeartbeats 1500000 in
theorem norm_gate_uniform :
    ∃ ε>0, ∀ v : NR, (∀ i, |v i|<ε) →
      0<normE5 (fromNR v) ∧ 10<40*qd v-(qc v)^2 ∧
      ∀ x,0<8*(discQuad (qc v) (qd v) x)^3-5*(discCubic (qc v) (ce v) (cf v) x)^2 := by
  have e5 : Continuous (fun v:NR=>normE5 (fromNR v)) := by
    unfold normE5 normJ6 normC normB normL normY;fun_prop
  have e4 : Continuous (fun v:NR=>normE4 (fromNR v)) := by
    unfold normE4 normJ6 normC normB normL normY;fun_prop
  have e3 : Continuous (fun v:NR=>normE3 (fromNR v)) := by
    unfold normE3 normJ6 normC normB normL normY;fun_prop
  have ny : Continuous (fun v:NR=>normY (fromNR v)) := by unfold normY;fun_prop
  have nl : Continuous (fun v:NR=>normL (fromNR v)) := by unfold normL normY;fun_prop
  have z5 : normE5 (fromNR (0:NR))=33/8 := by rw [fromNR_zero];exact normalize_reference.2.2.2.2.1
  have hc : ContinuousAt qc 0 := (continuous_const.mul e4).continuousAt.div e5.continuousAt (by rw [z5];norm_num)
  have hd : ContinuousAt qd 0 := e3.continuousAt.div e5.continuousAt (by rw [z5];norm_num)
  have he : ContinuousAt ce 0 := ((continuousAt_const.mul ny.continuousAt).sub hc).sub (continuousAt_const.mul hd)
  have hf : ContinuousAt cf 0 := nl.continuousAt.sub hd
  have hdisc : ContinuousAt (fun v:NR=>40*qd v-(qc v)^2) 0 := (continuousAt_const.mul hd).sub (hc.pow 2)
  have a4 : ContinuousAt q4 0 := by unfold q4;fun_prop
  have a3 : ContinuousAt q3 0 := by unfold q3;fun_prop
  have a2 : ContinuousAt q2 0 := by unfold q2;fun_prop
  have a1 : ContinuousAt q1 0 := by unfold q1;fun_prop
  have a0 : ContinuousAt q0 0 := by unfold q0;fun_prop
  have p4 : ContinuousAt s4 0 := by unfold s4;fun_prop
  have p3 : ContinuousAt s3 0 := by unfold s3;fun_prop
  have p2 : ContinuousAt s2 0 := by unfold s2;fun_prop
  have p1 : ContinuousAt s1 0 := by unfold s1;fun_prop
  have p0 : ContinuousAt s0 0 := by unfold s0;fun_prop
  obtain ⟨zC,zD,_,_,z4,z3,z2,z1,z0⟩ := ref_gate_values
  have ep : ∀ᶠ v in 𝓝 (0:NR),0<normE5 (fromNR v) :=
    e5.continuousAt.eventually (lt_mem_nhds (by change 0 < normE5 (fromNR (0:NR)); rw [z5];norm_num))
  have ed : ∀ᶠ v in 𝓝 (0:NR),10<40*qd v-(qc v)^2 :=
    hdisc.eventually (lt_mem_nhds (by change 10 < 40*qd (0:NR) - (qc 0)^2; rw [zC,zD];norm_num))
  have e4' := Metric.tendsto_nhds.mp p4 (1/10) (by norm_num)
  have e3' := Metric.tendsto_nhds.mp p3 (1/10) (by norm_num)
  have e2' := Metric.tendsto_nhds.mp p2 (1/10) (by norm_num)
  have e1' := Metric.tendsto_nhds.mp p1 (1/10) (by norm_num)
  have e0' := Metric.tendsto_nhds.mp p0 (1/10) (by norm_num)
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
    (ep.and (ed.and (e4'.and (e3'.and (e2'.and (e1'.and e0'))))))
  refine ⟨ε,hε,fun v hv=>?_⟩
  have hdist : dist v 0<ε := (dist_pi_lt_iff hε).mpr fun i=>by simpa [Real.dist_eq] using hv i
  obtain ⟨hpos,hG,h4,h3,h2,h1,h0⟩ := h hdist
  refine ⟨hpos,hG,fun x=>?_⟩
  simp only [Real.dist_eq,z4,z3,z2,z1,z0] at h4 h3 h2 h1 h0
  have P := perturbed_quartic_positive (s4 v-62100) (s3 v+2700) (s2 v-3060)
    (s1 v+80) (s0 v-9) (x-1/6) 1
    h4.le (by simpa only [sub_neg_eq_add] using h3.le) h2.le
    (by simpa only [sub_neg_eq_add] using h1.le) h0.le (Or.inr one_ne_zero)
  have eq := shifted_quartic v (x-1/6)
  have hx : x-1/6+1/6=x := by ring
  rw [hx] at eq
  unfold refH at P
  nlinarith only [P,eq]
#print axioms norm_gate_uniform
end
end StructureCompetition.PrefixFamilies
