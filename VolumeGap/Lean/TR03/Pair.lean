module

public import TR03.NoiseSpec
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The common noise floor survives two readings in a group.
Large groups and unlabelled readings require only positivity. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TR03
open Matrix Finset

namespace Pair
variable {τ κ : Type*} {C : Sq τ} {a : ℝ}

def energy (C : Sq τ) (x : τ → ℝ) (S : Finset τ) : ℝ :=
  ∑ i ∈ S, x i * ∑ j ∈ S, C i j * x j

theorem energy_nonneg (hC : C.PosSemidef) (x : τ → ℝ) (S : Finset τ) :
    0 ≤ energy C x S := by
  have h := (hC.submatrix (fun i : S => i.val)).dotProduct_mulVec_nonneg (fun i => x i.val)
  simp only [mulVec,dotProduct,Pi.star_apply,star_trivial,submatrix_apply] at h
  unfold energy
  rw [← sum_finset_coe _ S]
  refine h.trans_eq (sum_congr rfl fun i _ => congrArg (x i.val * ·) ?_)
  exact sum_finset_coe (fun j => C i.val j * x j) S

theorem at_most_two [DecidableEq τ] (hC : C.PosSemidef) (x : τ → ℝ)
    (S : Finset τ) (hs : S.card ≤ 2)
    (he : ∀ i ∈ S, ∀ j ∈ S, C i i = C j j ∧ 2*a ≤ C i i + C i j) :
    a * ((∑ i ∈ S, x i) * (∑ i ∈ S, x i)) ≤ energy C x S := by
  have h : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases h with h | h | h
  · rw [card_eq_zero.mp h]
    simp [energy]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    have h' := (he i (mem_singleton_self i) i (mem_singleton_self i)).2
    simp only [energy,sum_singleton]
    linarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg (x i))]
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
  obtain ⟨hd,ha⟩ := he i (mem_insert_self _ _) j (mem_insert_of_mem (mem_singleton_self j))
  have ht : Cᵀ = C := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
  have he' : C j i = C i j := congrArg (fun A : Sq τ => A i j) ht
  have hn : 0 ≤ C i i - C i j := by
    have h₁ := energy_nonneg hC (fun k => if k = i then 1 else -1) {i,j}
    simp [energy,hij,Ne.symm hij,← hd,he'] at h₁
    linarith only [h₁]
  simp only [energy,sum_insert (show i ∉ ({j} : Finset τ) by simp [hij]),sum_singleton,← hd,he']
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (x i + x j)),
    mul_nonneg hn (sq_nonneg (x i - x j))]

variable [Fintype τ] [DecidableEq κ] {q : τ → Option κ}

/-- Sum the quadratic form over disjoint label classes. -/
theorem split_energy [Fintype κ] (h₀ : ∀ i j, q i ≠ q j → C i j = 0) (x : τ → ℝ) :
    x ⬝ᵥ C *ᵥ x =
      energy C x (univ.filter fun i => q i = none) +
      ∑ b, energy C x (univ.filter fun i => q i = some b) := by
  have hu (b : Option κ) :
      (∑ i ∈ univ.filter (fun i => q i = b), x i * (C *ᵥ x) i) =
      energy C x (univ.filter fun i => q i = b) := by
    refine sum_congr rfl fun i hi => congrArg (x i * ·) ?_
    change ∑ j, C i j * x j = ∑ j ∈ univ.filter (fun j => q j = b), C i j * x j
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : q j = b
    · rw [ite_eq_left hj]
    rw [ite_eq_right hj,h₀ i j (fun h => hj (h.symm.trans (mem_filter.mp hi).2)),zero_mul]
  rw [dotProduct,← sum_fiberwise univ q,Fintype.sum_option]
  simp only [hu]

theorem clean_value (q : τ → Option κ) (J : Finset κ) (x : τ → ℝ)
    (b : κ) (hb : b ∉ J) :
    (clean q J *ᵥ x) b = ∑ i ∈ univ.filter (fun i => q i = some b), x i := by
  simp [clean,mulVec,dotProduct,hb,sum_filter,ite_mul]

end Pair

theorem noise_proved (τ κ : Type*) [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] :
    NoiseGoal τ κ := by
  intro q J a C ha hC h₀ hs he
  have h : ((clean q J)ᵀ * clean q J).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (clean q J)
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (hC.isHermitian.sub (h.smul ha).isHermitian) fun x => ?_
  rw [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,sub_nonneg,dotProduct_smul,
    ← mulVec_mulVec,dotProduct_mulVec x (clean q J)ᵀ,vecMul_transpose,smul_eq_mul,
    Pair.split_energy h₀,dotProduct,mul_sum]
  refine le_add_of_nonneg_of_le (Pair.energy_nonneg hC x _) (sum_le_sum fun b _ => ?_)
  by_cases hb : b ∈ J
  · have hz : (clean q J *ᵥ x) b = 0 := by simp [clean,mulVec,dotProduct,hb]
    rw [hz,zero_mul,mul_zero]
    exact Pair.energy_nonneg hC _ _
  rw [Pair.clean_value _ _ _ _ hb]
  exact Pair.at_most_two hC x _ (hs b hb) fun i hi j hj =>
    he i j b (mem_filter.mp hi).2 (mem_filter.mp hj).2

end TR03
