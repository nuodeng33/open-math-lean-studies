import Prop47ActualFrameStep
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UniformSpace.HeineCantor
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section
set_option maxRecDepth 1400

abbrev Prop47Disk25 := Metric.closedBall (0:EuclideanSpace ℝ (Fin 25)) 1

/-- Radial finite-step Gram--Schmidt lifts every genuine rank-eight projector
family on the closed Euclidean 25-ball. No abstract lifting axiom. -/
theorem prop47_actual_disk_frame_lift (P:Prop47Disk25→Mat33)
    (hP:Continuous P) (hgr:∀ x,P x∈Gr8):
    ∃ F:Prop47Disk25→Fin 8→E32,Continuous F ∧ (∀ x,IsFrame8 (F x)) ∧
      (∀ x,projOfFrame (F x)=P x) := by
  let z₀:Prop47Disk25:=⟨0,by simp⟩
  have huc:UniformContinuous P:=CompactSpace.uniformContinuous_of_continuous hP
  obtain ⟨δ,hδ,hucδ⟩:=Metric.uniformContinuous_iff.mp huc (1/33) (by norm_num)
  obtain ⟨n,hn⟩:=exists_nat_one_div_lt hδ
  let N:=n+1
  have hN:0<(N:ℝ):=by exact_mod_cast Nat.succ_pos n
  have hNδ:1/(N:ℝ)<δ:=by simpa [N,Nat.cast_add] using hn
  let a:ℕ→ℝ:=fun j=>(min j N:ℕ)/(N:ℝ)
  have ha0 (j:ℕ):0≤a j:=by dsimp [a];positivity
  have ha1 (j:ℕ):a j≤1:=by
    dsimp [a]
    apply (div_le_iff₀ hN).mpr
    rw [one_mul]
    exact_mod_cast min_le_right j N
  let sc:ℕ→Prop47Disk25→Prop47Disk25:=fun j x=>
    ⟨a j • x.val,by
      have hx:‖x.val‖≤1:=by
        have hh:dist x.val 0≤1:=Metric.mem_closedBall.mp x.property
        simpa only [dist_zero_right] using hh
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha0 j)]
      exact (mul_le_mul_of_nonneg_right (ha1 j) (norm_nonneg _)).trans (by simpa only [one_mul] using hx)⟩
  have hcsc (j:ℕ):Continuous (sc j):=by
    exact ((continuous_const : Continuous (fun _ : Prop47Disk25=>a j)).smul continuous_subtypeVal).subtype_mk _
  have hs0 (x:Prop47Disk25):sc 0 x=z₀:=by
    apply Subtype.ext
    simp [sc,a,z₀]
  have hsN (x:Prop47Disk25):sc N x=x:=by
    apply Subtype.ext
    simp [sc,a,hN.ne']
  have haDiff (j:ℕ):0≤a (j+1)-a j ∧ a (j+1)-a j≤1/(N:ℝ):=by
    have h₁:min j N≤min (j+1) N:=by omega
    have h₂:min (j+1) N≤min j N+1:=by omega
    have h₁':((min j N:ℕ):ℝ)≤((min (j+1) N:ℕ):ℝ):=by exact_mod_cast h₁
    have h₂':((min (j+1) N:ℕ):ℝ)≤((min j N:ℕ):ℝ)+1:=by exact_mod_cast h₂
    dsimp [a]
    rw [←sub_div]
    exact ⟨div_nonneg (sub_nonneg.mpr h₁') hN.le,(div_le_div_iff_of_pos_right hN).mpr (by linarith)⟩
  have hdist (j:ℕ) (x:Prop47Disk25):dist (sc j x) (sc (j+1) x)<δ:=by
    change dist (a j • x.val) (a (j+1) • x.val)<δ
    have hx:‖x.val‖≤1:=by
      have hh:dist x.val 0≤1:=Metric.mem_closedBall.mp x.property
      simpa only [dist_zero_right] using hh
    have hd:=haDiff j
    rw [dist_comm,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd.1]
    exact (mul_le_mul_of_nonneg_left hx hd.1).trans_lt (by rw [mul_one];exact hd.2.trans_lt hNδ)
  have hclose (j:ℕ) (x:Prop47Disk25):‖P (sc j x)-P (sc (j+1) x)‖<1/33:=by
    have ht:dist (P (sc j x)) (P (sc (j+1) x))<1/33:=hucδ (hdist j x)
    simpa only [dist_eq_norm] using ht
  have hex (j:ℕ):∃ F:Prop47Disk25→Fin 8→E32,Continuous F ∧ (∀ x,IsFrame8 (F x)) ∧
      (∀ x,projOfFrame (F x)=P (sc j x)):=by
    induction j with
    | zero=>
      obtain ⟨F,hF,hp⟩:=hgr z₀
      exact ⟨fun _=>F,continuous_const,fun _=>hF,fun x=>by rw [hs0];exact hp⟩
    | succ j ih=>
      obtain ⟨F,hF,hfr,hproj⟩:=ih
      exact prop47_closeFrameStep (P∘sc j) (P∘sc (j+1)) (hP.comp (hcsc _))
        (fun x=>hgr _) (hclose j) F hF hfr hproj
  obtain ⟨F,hF,hfr,hproj⟩:=hex N
  exact ⟨F,hF,hfr,fun x=>by simpa only [hsN] using hproj x⟩

#print axioms prop47_actual_disk_frame_lift
end
end MultiplicationBudget.DropUnion
