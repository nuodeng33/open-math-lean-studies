module

public import BCWire.Images

@[expose] public section

/-! Chapter 4 §4.5. Use the variational definition of the smaller singular
value of a real 3 by 2 matrix. Both zero columns are permitted. -/
namespace MultiplicationBudget.RegularB
open Set Metric PairB
noncomputable section

abbrev Coordinates := ℝ × Triple × Triple
abbrev Ratio := {u : ℝ × ℝ // u ∈ circle}
def eucl : Triple ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := MeanPair.asEuclidean 2

def combination (v w : Triple) (q : ℝ × ℝ) : Triple := q.1 • v + q.2 • w

def sigma (v w : Triple) : ℝ := sInf ((fun q => ‖eucl (combination v w q)‖) '' circle)

def residual (z : Coordinates) := |z.1| + sigma z.2.1 z.2.2

def RankOne (z : Coordinates) := z.1 = 0 ∧ parallel z.2.1 z.2.2

theorem sigma_attained (v w : Triple) :
    ∃ q ∈ circle, ‖eucl (combination v w q)‖ = sigma v w ∧
      ∀ r ∈ circle, sigma v w ≤ ‖eucl (combination v w r)‖ := by
  have hc : Continuous (fun q => ‖eucl (combination v w q)‖) := by
    unfold combination; fun_prop
  have hn : circle.Nonempty := ⟨(1,0),by norm_num [circle]⟩
  obtain ⟨q,hq,hmin⟩ := circle_compact.exists_isMinOn hn hc.continuousOn
  have he : sigma v w = ‖eucl (combination v w q)‖ :=
    IsLeast.csInf_eq ⟨⟨q,hq,rfl⟩,by rintro _ ⟨r,hr,rfl⟩; exact hmin hr⟩
  exact ⟨q,hq,he.symm,fun _ hr => he.trans_le (hmin hr)⟩

theorem sigma_nonneg (v w : Triple) : 0 ≤ sigma v w := by
  obtain ⟨_,_,he,_⟩ := sigma_attained v w
  exact (norm_nonneg _).trans_eq he

theorem slope_bounds {q : ℝ × ℝ} (hq : q ∈ circle) : |q.1| ≤ 1 ∧ |q.2| ≤ 1 := by
  change q.1^2 + q.2^2 = 1 at hq
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg q.1,sq_nonneg q.2]

theorem unit_kernel {v w : Triple} (hp : parallel v w) :
    ∃ q ∈ circle, combination v w q = 0 := by
  by_cases hv : v = 0
  · exact ⟨(1,0),by norm_num [circle],by simp [combination,hv]⟩
  obtain ⟨k,hk⟩ := hp.factor hv
  obtain ⟨t,_,ht⟩ := on_circle (-k)
  refine ⟨_,ht,?_⟩
  rw [combination,hk,smul_smul,←add_smul]
  simp [mul_comm]

theorem rank_projection (z : Coordinates) :
    ∃ z' : Coordinates, RankOne z' ∧ dist z' z ≤ residual z := by
  obtain ⟨⟨a,b⟩,hq,he,_⟩ := sigma_attained z.2.1 z.2.2
  obtain ⟨ha,hb⟩ := slope_bounds hq
  change a^2+b^2=1 at hq
  let u := combination z.2.1 z.2.2 (a,b)
  let v := z.2.1 - a • u
  let w := z.2.2 - b • u
  have hpar : parallel v w := by
    intro i j
    simp only [v,w,u,combination,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination (z.2.1 j*z.2.2 i-z.2.1 i*z.2.2 j)*hq
  have hnorm : ‖u‖ ≤ sigma z.2.1 z.2.2 := by
    rw [←he]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le (eucl u) i
  have hdis (v : Triple) (t : ℝ) (ht : |t| ≤ 1) :
      dist (v-t • u) v ≤ sigma z.2.1 z.2.2 := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hnorm
  refine ⟨(0,v,w),⟨rfl,hpar⟩,?_⟩
  rw [Prod.dist_eq,Prod.dist_eq,dist_zero_left,Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (sigma_nonneg ..))
    ((max_le (hdis _ a ha) (hdis _ b hb)).trans (le_add_of_nonneg_left (abs_nonneg _)))

theorem residual_le (z z' : Coordinates) (hr : RankOne z') :
    residual z ≤ (1+2*‖eucl.toContinuousLinearMap‖)*dist z z' := by
  obtain ⟨q,hq,hzero⟩ := unit_kernel hr.2
  obtain ⟨ha,hb⟩ := slope_bounds hq
  obtain ⟨_,_,_,hmin⟩ := sigma_attained z.2.1 z.2.2
  have hd₁ : |z.1| ≤ dist z z' := by
    rw [Prod.dist_eq,hr.1,dist_zero_right,Real.norm_eq_abs]; exact le_max_left ..
  have hd₂ : dist z.2.1 z'.2.1 ≤ dist z z' := by
    rw [Prod.dist_eq (x:=z) (y:=z'),Prod.dist_eq (x:=z.2) (y:=z'.2)]
    exact (le_max_left ..).trans (le_max_right ..)
  have hd₃ : dist z.2.2 z'.2.2 ≤ dist z z' := by
    rw [Prod.dist_eq (x:=z) (y:=z'),Prod.dist_eq (x:=z.2) (y:=z'.2)]
    exact (le_max_right ..).trans (le_max_right ..)
  have hbound : ‖combination z.2.1 z.2.2 q‖ ≤ 2*dist z z' := by
    have he : combination z.2.1 z.2.2 q =
        q.1 • (z.2.1-z'.2.1) + q.2 • (z.2.2-z'.2.2) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← combination,← combination,hzero,sub_zero]
    rw [he,two_mul]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_eq_abs,←dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg ha).trans hd₂
    rw [norm_smul,Real.norm_eq_abs,←dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hb).trans hd₃
  have hv := (hmin q hq).trans ((eucl.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)))
  unfold residual
  linarith only [hd₁,hv]

theorem corner_sigma (e : ℝ) : sigma ![e,0,0] ![0,e,0] = |e| := by
  obtain ⟨⟨a,b⟩,hq,he,_⟩ := sigma_attained ![e,0,0] ![0,e,0]
  change a^2+b^2=1 at hq
  rw [←he]
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,sq_abs]
  change ∑ i : Fin 3, (combination ![e,0,0] ![0,e,0] (a,b) i)^2 = _
  simp [Fin.sum_univ_succ,combination]
  linear_combination e^2*hq

#print axioms Coordinates
#print axioms Ratio
#print axioms eucl
#print axioms combination
#print axioms sigma
#print axioms residual
#print axioms RankOne
#print axioms sigma_attained
#print axioms sigma_nonneg
#print axioms slope_bounds
#print axioms unit_kernel
#print axioms rank_projection
#print axioms residual_le
#print axioms corner_sigma
end
end MultiplicationBudget.RegularB
