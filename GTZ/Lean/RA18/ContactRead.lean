module

public import RA18.ContactDrift
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every choice of nonzero null vectors reads all label weights
at any minimum whose row outer products are independent. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

open scoped Classical

def readings (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ)
    (z : ↥(tightSets A w) → Fin r → ℝ) : Matrix ↥(tightSets A w) ι ℝ :=
  Matrix.of fun S i => ((A *ᵥ z S) i)^2

theorem read_cost (z : ↥(tightSets A w) → Fin r → ℝ) (v : ι → ℝ) (S : ↥(tightSets A w)) :
    (readings A w z *ᵥ v) S = cost A v (z S) :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem Minimum.read_all (hm : Minimum A w) (hr : 1 ≤ r)
    (hi : LinearIndependent ℝ (moment A))
    (z : ↥(tightSets A w) → Fin r → ℝ)
    (hker : ∀ S, z S ≠ 0 ∧ gap A w S.val (z S) = 0) :
    Function.Injective (readings A w z).mulVec := by
  have hx (v : ι → ℝ) (hv : ∑ i, v i ≤ 0) (hz : readings A w z *ᵥ v = 0) : v = 0 := by
    apply hm.no_drift hr hi z hker v hv
    intro S
    rw [← read_cost z v S,hz,Pi.zero_apply]
  intro x y he
  rcases le_total (∑ i, x i) (∑ i, y i) with h|h
  · exact sub_eq_zero.mp (hx (x-y) (by simp [sum_sub_distrib,h]) (by rw [mulVec_sub,he,sub_self]))
  · exact (sub_eq_zero.mp (hx (y-x) (by simp [sum_sub_distrib,h]) (by rw [mulVec_sub,he,sub_self]))).symm

theorem Minimum.read_prices (hm : Minimum A w) (hr : 1 ≤ r)
    (hi : LinearIndependent ℝ (moment A))
    (z : ↥(tightSets A w) → Fin r → ℝ)
    (hker : ∀ S, z S ≠ 0 ∧ gap A w S.val (z S) = 0) :
    ∃ p : ↥(tightSets A w) → ℝ, (∀ S, 0 < p S) ∧
      ∀ i, ∑ S, p S * ((A *ᵥ z S) i)^2 = 1 := by
  apply price_sum (readings A w z)
  intro v ht hp
  simp_rw [read_cost] at hp
  rw [hm.no_drift hr hi z hker v ht hp,mulVec_zero]
  simp

theorem Minimum.label_count (hm : Minimum A w) (hr : 1 ≤ r)
    (hi : LinearIndependent ℝ (moment A)) :
    Fintype.card ι ≤ (tightSets A w).card := by
  have hh := LinearMap.finrank_le_finrank_of_injective
    (f := (readings A w (pickNull hm)).mulVecLin)
    (hm.read_all hr hi _ (pickNull_ok hm))
  rwa [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe] at hh

end RA18.Weight
