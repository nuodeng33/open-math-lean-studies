import FourBoundaryRaw
import Mathlib.Topology.MetricSpace.Basic
open Polynomial Filter SignBudget Set
open scoped Topology
namespace MF01.FourBoundary
noncomputable section

def coeffVec (p : Poly) : Fin 17 → ℝ := fun i => p.coeff i
def attainable : Set (Fin 17 → ℝ) := coeffVec '' {p : Poly | Feasible 4 p}

theorem coeffVec_injective {p q : Poly} (hp : p.natDegree ≤ 16) (hq : q.natDegree ≤ 16)
    (he : coeffVec p = coeffVec q) : p = q := by
  ext i
  by_cases hi : i < 17
  · exact congrFun he ⟨i,hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)]

theorem trial_continuous (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) (σ : ℝ)
    {b ε : ℝ → ℝ} (hb : Continuous b) (he : Continuous ε) :
    Continuous fun u => coeffVec (trialOutput j k σ (b u) (ε u)) := by
  apply continuous_pi
  intro i
  simp only [coeffVec,trialOutput,coeff_C_mul,coeff_add,pow_two]
  simp only [coeff_mul]
  simp only [coeff_add, coeff_C_mul,coeff_X_pow]
  fun_prop

theorem inputJ_degree (j : Fin 7 → ℝ) : (inputJ j).natDegree ≤ 6 := by
  simp only [inputJ, Fin.sum_univ_succ]
  compute_degree!

theorem inputK_degree (k : Fin 6 → ℝ) : (inputK k).natDegree ≤ 5 := by
  simp only [inputK, Fin.sum_univ_succ]
  compute_degree!

theorem trial_zero_degree (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) {σ b : ℝ}
    (hσ : σ ≠ 0) (hb : b ≠ 0) :
    (trialOutput j k σ b 0).natDegree = 14 := by
  have hJ := inputJ_degree j
  have hK := inputK_degree k
  have h7 : (C b*X^7 : Poly).natDegree = 7 := by simp [hb]
  have hP : (C b*X^7+inputJ j : Poly).natDegree = 7 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega),h7]
  have hPpow : ((C b*X^7+inputJ j : Poly)^2).natDegree = 14 := by
    rw [natDegree_pow,hP]
  simp only [trialOutput,map_zero,zero_mul,zero_add]
  rw [natDegree_C_mul hσ,natDegree_add_eq_left_of_natDegree_lt (by omega),hPpow]

theorem trial_limit_missing (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) {σ b : ℝ}
    (hσ : σ ≠ 0) (hbk : 0 < b*k 5) :
    coeffVec (trialOutput j k σ b 0) ∈ closure attainable \ attainable := by
  have hb : b ≠ 0 := by intro h; rw [h,zero_mul] at hbk; exact lt_irrefl _ hbk
  have ht : Tendsto (fun ε => coeffVec (trialOutput j k σ b ε))
      (𝓝[>] 0) (𝓝 (coeffVec (trialOutput j k σ b 0))) :=
    ((trial_continuous j k σ continuous_const continuous_id).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have evL := epsilon_chart_lift j k b hbk
  have evp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, coeffVec (trialOutput j k σ b ε) ∈ attainable := by
    filter_upwards [evL,evp] with ε he hp
    obtain ⟨s,t,e,F,G,_,hA,hV,hW,hZ⟩ := he
    exact ⟨_,trial_lift_feasible j k σ b ε hb hp.ne' s t e F G hA hV hW hZ,rfl⟩
  have hdeg := trial_zero_degree j k hσ hb
  refine ⟨mem_closure_of_tendsto ht ev,?_⟩
  rintro ⟨p,hp,he⟩
  have pp := coeffVec_injective hp.bound (by omega : (trialOutput j k σ b 0).natDegree ≤ 16) he
  rw [pp] at hp
  have hh := original_four_degree_gap hp
  omega

#print axioms trial_limit_missing
end
end MF01.FourBoundary
