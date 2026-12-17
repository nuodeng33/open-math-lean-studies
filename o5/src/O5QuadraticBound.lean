module

public import Batteries.Tactic.OpenPrivate
public import O5QuadraticFlow
public import O5SmallFlow

@[expose] public section

open MAIS.SelectionEnergy (firstWeight secondWeight outputWeight coordinate)

open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy Finset Filter Set
open scoped Topology
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

omit [Group G] [DecidableEq G] [DecidableEq I] in
private theorem coord_bounds (p : Params I G) (i : I) (a : G) :
    |p.1 i a| ≤ ‖p‖ ∧ |p.2.1 i a| ≤ ‖p‖ ∧ |p.2.2 i a| ≤ ‖p‖ := by
  exact ⟨(norm_le_pi_norm _ a).trans ((norm_le_pi_norm _ i).trans (norm_fst_le p)),
    (norm_le_pi_norm _ a).trans ((norm_le_pi_norm _ i).trans ((norm_fst_le p.2).trans (norm_snd_le p))),
    (norm_le_pi_norm _ a).trans ((norm_le_pi_norm _ i).trans ((norm_snd_le p.2).trans (norm_snd_le p)))⟩

omit [Group G] [DecidableEq G] [DecidableEq I] in
theorem quadraticDLogits_bound (p d : Params I G) (a b c : G) :
    |quadraticDLogits p d a b c| ≤ 12*(Fintype.card I:ℝ)*‖p‖^2*‖d‖ := by
  have hRow (i : I) : |p.1 i a+p.2.1 i b| ≤ 2*‖p‖ :=
    (abs_add_le _ _).trans (by linarith [(coord_bounds p i a).1,(coord_bounds p i b).2.1])
  have hRow' (i : I) : |d.1 i a+d.2.1 i b| ≤ 2*‖d‖ :=
    (abs_add_le _ _).trans (by linarith [(coord_bounds d i a).1,(coord_bounds d i b).2.1])
  unfold quadraticDLogits
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : I, 12*‖p‖^2*‖d‖ := by
      apply sum_le_sum
      intro i _
      apply (abs_add_le _ _).trans
      simp only [abs_mul,show |(2:ℝ)| = 2 by norm_num,abs_pow]
      have h₁ :
          2*|p.1 i a+p.2.1 i b| *|d.1 i a+d.2.1 i b| *|p.2.2 i c| ≤
            2*(2*‖p‖)*(2*‖d‖)*‖p‖ :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hRow i) (by norm_num))
          (hRow' i) (abs_nonneg _) (by positivity)) (coord_bounds p i c).2.2
          (abs_nonneg _) (by positivity)
      have h₂ : |p.1 i a+p.2.1 i b|^2*|d.2.2 i c| ≤ (2*‖p‖)^2*‖d‖ :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hRow i) 2) (coord_bounds d i c).2.2
          (abs_nonneg _) (sq_nonneg _)
      exact (add_le_add h₁ h₂).trans_eq (by ring)
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

omit [DecidableEq G] [DecidableEq I] in
theorem quadraticDataPartial_bound (p d : Params I G) :
    |quadraticDataPartial p d| ≤ 24*(Fintype.card I:ℝ)*‖p‖^2*‖d‖ := by
  let B := 12*(Fintype.card I:ℝ)*‖p‖^2*‖d‖
  have hB (a b c : G) : |quadraticDLogits p d a b c| ≤ B :=
    quadraticDLogits_bound p d a b c
  have hrow (a b : G) :
      |(∑ c, softmaxQ (quadraticLogits p a b) c * quadraticDLogits p d a b c) -
        quadraticDLogits p d a b (a*b)| ≤ 2*B := by
    apply (abs_sub _ _).trans
    have hCE : |∑ c, softmaxQ (quadraticLogits p a b) c * quadraticDLogits p d a b c| ≤ B := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ c, softmaxQ (quadraticLogits p a b) c * B := by
          apply sum_le_sum
          intro c _
          rw [abs_mul,abs_of_nonneg (softmaxQ_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (hB a b c) (softmaxQ_nonneg _ _)
        _ = _ := by rw [← Finset.sum_mul, softmaxQ_sum,one_mul]
    linarith [hB a b (a*b)]
  unfold quadraticDataPartial tableMean
  rw [abs_div,abs_of_nonneg (sq_nonneg (Fintype.card G:ℝ))]
  apply (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2)).2
  calc
    _ ≤ ∑ a : G, ∑ b : G, 2*B := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => hrow a b)
    _ = _ := by simp [B]; ring

omit [Group G] in
private theorem coords_norm_le (i : I) (a : G) :
    ‖coordU i a‖ ≤ 1 ∧ ‖coordV i a‖ ≤ 1 ∧ ‖coordW i a‖ ≤ 1 := by
  simp only [coordU,coordV,coordW,Prod.norm_def,max_le_iff,norm_zero,zero_le_one,true_and,and_true,
    pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
  refine ⟨?_,?_,?_⟩ <;> intro j c <;> split_ifs <;> norm_num

theorem quadraticR_bound (p : Params I G) :
    ‖quadraticR p‖ ≤ 24*(Fintype.card I:ℝ)*‖p‖^2 := by
  let B := 24*(Fintype.card I:ℝ)*‖p‖^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h (d : Params I G) (hd : ‖d‖ ≤ 1) : ‖quadraticDataPartial p d‖ ≤ B := by
    rw [Real.norm_eq_abs]
    calc
      _ ≤ B*‖d‖ := quadraticDataPartial_bound p d
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hd hB
  change ‖quadraticR p‖ ≤ B
  simp only [quadraticR,Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg hB]
  exact ⟨fun i a => h _ (coords_norm_le i a).1,
    fun i a => h _ (coords_norm_le i a).2.1,
    fun i a => h _ (coords_norm_le i a).2.2⟩

omit [Group G] in
theorem covector_basis (p : Params I G) (i : I) (a : G) :
    euclideanCovector p (coordU i a) = p.1 i a ∧
    euclideanCovector p (coordV i a) = p.2.1 i a ∧
    euclideanCovector p (coordW i a) = p.2.2 i a := by
  simp [euclideanCovector,firstWeight,secondWeight,outputWeight,coordinate,coordU,coordV,coordW,
    smul_eq_mul,mul_ite,ite_and]

/-- Complete actual smooth trajectories, specified via the parameter
velocity and its true Euclidean directional-derivative relation. -/
def QuadraticPath (rate : ℝ) (p : ℝ → Params I G) : Prop :=
  ContinuousOn p (Ici 0) ∧ ∀ t > 0, ∃ v, HasDerivAt p v t ∧
    ∀ d, HasDerivAt (fun s : ℝ => quadraticObjective rate (p t+s • d))
      (euclideanCovector (-v) d) 0

theorem quadratic_path_deriv {p : ℝ → Params I G} {rate : ℝ} (h : QuadraticPath rate p)
    {t : ℝ} (ht : 0 < t) : HasDerivAt p (-((2*rate) • p t + quadraticR (p t))) t := by
  obtain ⟨v,hv,hg⟩ := h.2 t ht
  have hEq (d : Params I G) := (hg d).unique (hasDerivAt_quadraticObjective rate (p t) d)
  convert hv using 1
  apply Prod.ext
  · funext i a
    have hb := hEq (coordU i a)
    rw [(covector_basis (-v) i a).1,(covector_basis (p t) i a).1] at hb
    change -((2*rate)*(p t).1 i a + quadraticDataPartial (p t) (coordU i a)) = v.1 i a
    change -v.1 i a = _ at hb
    linarith
  · apply Prod.ext
    · funext i a
      have hb := hEq (coordV i a)
      rw [(covector_basis (-v) i a).2.1,(covector_basis (p t) i a).2.1] at hb
      change -((2*rate)*(p t).2.1 i a + quadraticDataPartial (p t) (coordV i a)) = v.2.1 i a
      change -v.2.1 i a = _ at hb
      linarith
    · funext i a
      have hb := hEq (coordW i a)
      rw [(covector_basis (-v) i a).2.2,(covector_basis (p t) i a).2.2] at hb
      change -((2*rate)*(p t).2.2 i a + quadraticDataPartial (p t) (coordW i a)) = v.2.2 i a
      change -v.2.2 i a = _ at hb
      linarith

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.quadraticR_bound
#print axioms MAIS.O5Regular.quadratic_path_deriv
