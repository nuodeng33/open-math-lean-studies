module

public import RecoveryMerge

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Rank
variable {U V : Dict (Ambient n) m} {x y z : Code m} {C : Fin m → Code m}
  {s h e a B γ : ℝ}

/-- The lower singular-value inequality on the original columns. -/
def RankAt (V : Dict (Ambient n) m) (s : ℝ) :=
  ∀ x : Code m, s * ‖(WithLp.toLp ((2 : ℕ) : ENNReal) x : Ambient m)‖ ≤ ‖fit V x‖

def ℓ₁ (z : Code m) := ∑ i, |z i|
theorem lpos (z : Code m) : 0 ≤ ℓ₁ z := Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem lmass (hz : 0 ≤ z) : ℓ₁ z = mass z := by
  apply Finset.sum_congr rfl
  exact fun i _ => abs_of_nonneg (hz i)

theorem one_two (x : Code m) : ℓ₁ x ≤ Real.sqrt m * ‖(WithLp.toLp 2 x : Ambient m)‖ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun i => |x i|)
  have he : ‖(WithLp.toLp 2 x : Ambient m)‖^2 = ∑ i, x i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [sq]
  have ht : (ℓ₁ x)^2 ≤ (Real.sqrt m * ‖(WithLp.toLp 2 x : Ambient m)‖)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),he]
    simpa [ℓ₁] using h
  exact le_of_sq_le_sq ht (by positivity)

theorem norm_fit (V : Dict (Ambient n) m) (x : Code m) :
    ‖fit V x‖ ≤ ℓ₁ x := by
  refine (norm_sum_le _ _).trans ?_
  simp [ℓ₁,norm_smul]

def mul (C : Fin m → Code m) : Code m →ₗ[ℝ] Code m where
  toFun x := ∑ i, x i • C i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,mul_smul]

def synth (V : Dict (Ambient n) m) : Code m →ₗ[ℝ] Ambient n where
  toFun x := fit V x
  map_add' := by intros; simp [fit,add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [fit,Finset.smul_sum,mul_smul]

def total (m : ℕ) : Code m →ₗ[ℝ] ℝ where
  toFun := mass
  map_add' := by intros; simp [mass,Finset.sum_add_distrib]
  map_smul' := by intros; simp [mass,Finset.mul_sum]

theorem composition (x : Code m) (C : Fin m → Code m) :
    mass (mul C x) = ∑ i, x i * mass (C i) := by
  change total m (∑ i, x i • C i) = _
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

theorem fit_mul (x : Code m) (C : Fin m → Code m) (U : Dict (Ambient n) m) :
    fit U (mul C x) = ∑ i, x i • fit U (C i) := by
  change synth U (∑ i, x i • C i) = _
  rw [map_sum]
  simp only [map_smul]
  rfl

structure Columns (V U : Dict (Ambient n) m) (C : Fin m → Code m) (e h : ℝ) : Prop where
  pos : ∀ i, 0 ≤ C i
  small : ∀ i, mass (C i) ≤ h
  approx : ∀ i, ‖(V i:Ambient n)-fit U (C i)‖ ≤ e

theorem error (H : Columns V U C e h) (x : Code m) :
    ‖fit V x - fit U (mul C x)‖ ≤ e * ℓ₁ x := by
  rw [fit_mul,fit,← Finset.sum_sub_distrib,ℓ₁,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_comm e]
  exact mul_le_mul_of_nonneg_left (H.approx i) (abs_nonneg _)

theorem total_bound (H : Columns V U C e h) (x : Code m) :
    |mass (mul C x)| ≤ h * ℓ₁ x := by
  rw [composition,ℓ₁,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (mass_nonneg (H.pos i)),mul_comm h]
  exact mul_le_mul_of_nonneg_left (H.small i) (abs_nonneg _)

end Rank
end Dictionary
