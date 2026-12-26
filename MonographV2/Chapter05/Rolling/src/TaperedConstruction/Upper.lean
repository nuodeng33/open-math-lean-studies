module

public import TaperedConstruction.Prefix
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open Filter
open scoped Topology

/-- The upper n coefficients of (X^(n+b)+c X^n) p below the next block. -/
def Upper (V : Space ℝ) (n b : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℕ → ℝ, ∃ p ∈ V, ∀ k < n, p.coeff k + c * p.coeff (k+b) = f k

variable {V : Space ℝ} {n : ℕ}

theorem Prefix.upper_near (h : Prefix V n) (b : ℕ) :
    ∀ᶠ c : ℝ in 𝓝 0, Upper V n b c := by
  choose p hp h₁ using fun j : Fin n => h (fun i => if i=j.val then 1 else 0)
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun c i j =>
    (p j).coeff i.val + c * (p j).coeff (i.val+b)
  have hA : A 0 = 1 := by
    ext i j
    simp [A,h₁ j i.val i.isLt,Matrix.one_apply,Fin.ext_iff]
  have hc : Continuous A := continuous_matrix (fun i j => by unfold A; fun_prop)
  have hn : (A 0).det ≠ 0 := by rw [hA,Matrix.det_one]; exact one_ne_zero
  filter_upwards [hc.matrix_det.continuousAt.eventually_ne hn] with c he
  intro f
  let v : Fin n → ℝ := fun i => f i
  let u := (A c)⁻¹.mulVec v
  have hu : (A c).mulVec u = v := by
    rw [show u = _ from rfl,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr he),Matrix.one_mulVec]
  refine ⟨∑ j : Fin n, u j • p j, V.sum_mem (fun j _ => V.smul_mem _ (hp j)),fun k hk => ?_⟩
  rw [finsetSum_coeff,finsetSum_coeff,Finset.mul_sum,← Finset.sum_add_distrib]
  have hj := congrFun hu ⟨k,hk⟩
  change ∑ j, ((p j).coeff k + c * (p j).coeff (k+b))*u j = f k at hj
  refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) hj
  rw [AddMonoidAlgebra.coeff_smul_apply,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,smul_eq_mul]
  ring

def mark (τ : ℝ) (j : ℕ) := τ * (2:ℝ)^j

lemma mark_ne {τ : ℝ} (ht : 0 < τ) {i j : ℕ} (h : i ≠ j) :
    mark τ i ≠ mark τ j := by
  exact fun e => h (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2) |>.injective
    (mul_left_cancel₀ ht.ne' e))

theorem Prefix.upper_all (h : Prefix V n) (b : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ i < b, Upper V n b (mark τ i) := by
  have hh : ∀ᶠ τ : ℝ in 𝓝 0, ∀ i ∈ Finset.range b, Upper V n b (mark τ i) := by
    apply (Finset.range b).eventually_all.mpr
    intro i _
    have hv : Tendsto (fun t => mark t i) (𝓝 0) (𝓝 0) := by
      have hm : Continuous (fun t => mark t i) := by unfold mark; fun_prop
      simpa only [mark,zero_mul] using hm.tendsto (0:ℝ)
    exact hv.eventually (h.upper_near b)
  obtain ⟨τ,ht,hτ⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨τ,ht,fun i hi => hτ i (Finset.mem_range.mpr hi)⟩

end
end MultiplicationBudget.TaperedConstruction
