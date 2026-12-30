import MenuDual

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open TiltChoice
variable {κ : Type*} [Fintype κ] {p : κ → ℝ} {z : κ → Eight → ℤ} {r : ℝ}

def meets (p : κ → ℝ) (z : κ → Eight → ℤ) (r : ℝ) :=
  (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧ (∀ k, z k ≠ 0) ∧
    ∀ x, (∑ k, p k * (castVec (z k) ⬝ᵥ x)^2) ≤ r * cost (toR rootG) x

theorem atom_bound (h : meets p z r) (k : κ) : p k * 2 ≤ r := by
  obtain ⟨x,hx,hb⟩ := obstruction (h.2.2.1 k)
  apply le_of_mul_le_mul_right _ hx
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb (h.1 k)).trans
    ((Finset.single_le_sum (f := fun j => p j * (castVec (z j) ⬝ᵥ x)^2)
      (fun j _ => mul_nonneg (h.1 j) (sq_nonneg _)) (mem_univ k)).trans (h.2.2.2 x))

theorem face_bound (h : meets p z r) : 2 ≤ (Fintype.card κ:ℝ) * r := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun k _ => atom_bound h k)
  rwa [← Finset.sum_mul,h.2.1,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh

theorem ceiling (h : meets p z r) : 2 ≤ 8 * r := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.2.2.2 (castVec (dual i)))
  simp only [real_norm8,unit_dual,Int.cast_ofNat,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at hh
  rw [Finset.sum_comm] at hh
  simp_rw [←Finset.mul_sum] at hh
  have hc := (Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => mul_le_mul_of_nonneg_left (all_tests (h.2.2.1 k)) (h.1 k))).trans hh
  rw [←Finset.sum_mul,h.2.1] at hc
  norm_num [Eight] at hc
  linarith

theorem edge {n : ℕ} (hn : 0 < n) (hi : n ≤ 8) (hr : 2 ≤ (n:ℝ) * r) :
    ∃ (p : Fin n → ℝ) (z : Fin n → Eight → ℤ), meets p z r := by
  let e : Fin n ↪ Eight := Fin.castLEEmb hi
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨fun _ => (n:ℝ)⁻¹, fun i => halfZ.col (e i), fun k => (inv_pos.mpr hp).le,
    ?_,fun i => live_col (e i),fun x => ?_⟩
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_inv_cancel₀ hp.ne']
  rw [←Finset.mul_sum,inv_mul_le_iff₀ hp,←mul_assoc]
  exact (sub_sum e x).trans (mul_le_mul_of_nonneg_right hr (positive8 x))

end
end TestCost
