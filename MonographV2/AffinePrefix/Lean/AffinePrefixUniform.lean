import AffinePrefixNormalized
import Mathlib.Topology.Instances.Real.Lemmas
namespace StructureCompetition.PrefixFamilies
open Set Filter Topology
open scoped Polynomial
noncomputable section
def rowFam (L M : ℕ→ℝ) (u : ℝ) (k : ℕ) : ℝ :=
  if 3≤k ∧ k≤10 then L k*u^(12-k)+M k*u^(11-k) else 0
theorem rowFam_zero (L M : ℕ→ℝ) : rowFam L M 0 = fun _=>0 := by
  funext k
  unfold rowFam
  split
  · rename_i h
    have h1 : 12-k≠0 := by omega
    have h2 : 11-k≠0 := by omega
    simp [zero_pow h1,zero_pow h2]
  · rfl
theorem rowFam_cont (L M : ℕ→ℝ) (k : ℕ) :
    Continuous (fun u=>rowFam L M u k) := by
  unfold rowFam
  split <;> fun_prop
theorem normE5_cont {h : ℝ → ℕ→ℝ} (hc : ∀ i, Continuous (fun u => h u i)) :
    Continuous (fun u=>normE5 (h u)) := by
  unfold normE5 normJ6 normC normB normL normY
  fun_prop
theorem normE4_cont {h : ℝ → ℕ→ℝ} (hc : ∀ i, Continuous (fun u => h u i)) :
    Continuous (fun u=>normE4 (h u)) := by
  unfold normE4 normJ6 normC normB normL normY
  fun_prop
theorem normE3_cont {h : ℝ → ℕ→ℝ} (hc : ∀ i, Continuous (fun u => h u i)) :
    Continuous (fun u=>normE3 (h u)) := by
  unfold normE3 normJ6 normC normB normL normY
  fun_prop
def normalizedDisc (A : ℝ) (h : ℕ→ℝ) (u : ℝ) :=
  40*normE5 h*(normE3 h-A*normE5 h*u^2)-16*(normE4 h)^2
theorem real_quad_near (A : ℝ) (L M : ℕ→ℝ) :
    ∀ᶠ u in 𝓝 (0:ℝ), 0<normE5 (rowFam L M u) ∧
      0<normalizedDisc A (rowFam L M u) u := by
  let h := rowFam L M
  have hc := rowFam_cont L M
  have e5 : Continuous (fun u=>normE5 (h u)) := normE5_cont hc
  have e4 : Continuous (fun u=>normE4 (h u)) := normE4_cont hc
  have e3 : Continuous (fun u=>normE3 (h u)) := normE3_cont hc
  have cd : Continuous (fun u => normalizedDisc A (h u) u) := by
    unfold normalizedDisc
    fun_prop
  obtain ⟨_,_,_,_,h5,h4,h3⟩ := normalize_reference
  have z5 : 0<normE5 (h 0) := by
    change 0<normE5 (rowFam L M 0)
    rw [rowFam_zero,h5];norm_num
  have zd : 0<normalizedDisc A (h 0) 0 := by
    change 0<normalizedDisc A (rowFam L M 0) 0
    rw [rowFam_zero,normalizedDisc,h5,h4,h3]
    norm_num
  exact (e5.continuousAt.eventually (lt_mem_nhds z5)).and
    (cd.continuousAt.eventually (lt_mem_nhds zd))
theorem normalized_two_sides (A : ℝ) (L M : ℕ→ℝ) :
    ∃ u > 0, (0<normE5 (rowFam L M u) ∧ 0<normalizedDisc A (rowFam L M u) u) ∧
      (0<normE5 (rowFam L M (-u)) ∧ 0<normalizedDisc A (rowFam L M (-u)) (-u)) := by
  obtain ⟨ε,he,h⟩ := Metric.eventually_nhds_iff.mp (real_quad_near A L M)
  refine ⟨ε/2,by linarith,h ?_,h ?_⟩
  · rw [Real.dist_eq,sub_zero,abs_of_nonneg (by linarith : 0≤ε/2)];linarith
  · rw [Real.dist_eq,sub_zero,abs_of_nonpos (by linarith : -(ε/2)≤0)];linarith
#print axioms normalized_two_sides
end
end StructureCompetition.PrefixFamilies
