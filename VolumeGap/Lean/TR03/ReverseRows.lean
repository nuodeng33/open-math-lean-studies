module

public import TR03.ReverseThin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select 2r rows with a one-sided Gram estimate for an isometry
of width at most 3r/2. No row weights enter the result. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Reverse
open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {t p r : ℕ}

omit [Fintype κ] [DecidableEq κ] in
theorem split_rows (f : Fin t ↪ ι) (hp : t+p=Fintype.card ι) :
    ∃ e : Fin p ↪ ι, ∀ g : ι → ℝ, (∑ i, g (f i)) + ∑ j, g (e j) = ∑ k, g k := by
  let S := (univ.map f)ᶜ
  have hS : Fintype.card (Fin p) = Fintype.card S := by
    rw [Fintype.card_fin,Fintype.card_coe,card_compl,card_map,card_univ,Fintype.card_fin]
    omega
  let d := Fintype.equivOfCardEq hS
  let e : Fin p ↪ ι := ⟨fun j => (d j).val,Subtype.val_injective.comp d.injective⟩
  refine ⟨e,fun g => ?_⟩
  have he : ∑ j, g (e j) = ∑ i ∈ S, g i :=
    (d.sum_comp (fun i : S => g i.val)).trans (sum_finset_coe g S)
  rw [he,← sum_map, sum_add_sum_compl]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem row_gram (U : Matrix ι κ ℝ) (f : Fin t ↪ ι) (e : Fin p ↪ ι)
    (h : ∀ g : ι → ℝ, (∑ i, g (f i)) + ∑ j, g (e j) = ∑ k, g k) :
    (U.submatrix f id)ᵀ * U.submatrix f id + (U.submatrix e id)ᵀ * U.submatrix e id =
      Uᵀ * U := by
  ext i j
  exact h (fun k => U k i * U k j)

omit [DecidableEq ι] in
theorem col_proj {U : Matrix ι κ ℝ} (h : Uᵀ * U = 1) :
    Projection (U*Uᵀ) ∧ (U*Uᵀ).trace = Fintype.card κ := by
  refine ⟨⟨by rw [transpose_mul,transpose_transpose],?_⟩,?_⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,h,Matrix.one_mul]
  rw [Matrix.trace_mul_comm,h,trace_one]

theorem select_rows {U : Matrix ι κ ℝ} (hU : Uᵀ * U = 1) (hr : 0 < r)
    (hn : 2*r < Fintype.card ι) (hh : 2*Fintype.card κ ≤ 3*r) :
    ∃ e : Fin (2*r) ↪ ι,
      ((U.submatrix e id)ᵀ * U.submatrix e id -
        ((r:ℝ)/(28*Fintype.card ι)) • (1 : Sq κ)).PosSemidef := by
  obtain ⟨hp,ht⟩ := col_proj hU
  have hs : 2*(U*Uᵀ).trace ≤ 3*(r:ℝ) := by rw [ht]; exact_mod_cast hh
  obtain ⟨f,hf⟩ := remaining_cap hp hr hn hs
  obtain ⟨e,he⟩ := split_rows f (p := 2*r) (by omega)
  have hsplit := row_gram U f e he
  rw [hU] at hsplit
  let γ := (r:ℝ)/(28*Fintype.card ι)
  have hg : 0 < 1-γ := by
    have hx : (2:ℝ)*r < Fintype.card ι := by exact_mod_cast hn
    unfold γ
    rw [sub_pos,div_lt_iff₀ (by linarith : 0 < 28*(Fintype.card ι:ℝ))]
    linarith
  have step : ((1-γ) • (1 : Sq (Fin (Fintype.card ι - 2*r))) -
      U.submatrix f id * (U.submatrix f id)ᵀ).PosSemidef := hf
  have hu := flip hg step
  rw [sub_smul,one_smul] at hu
  refine ⟨e,?_⟩
  have heq : 1 - γ • (1 : Sq κ) - (U.submatrix f id)ᵀ * U.submatrix f id =
      (U.submatrix e id)ᵀ * U.submatrix e id - γ • (1 : Sq κ) := by
    rw [sub_right_comm]
    exact congrArg (fun A : Sq κ => A - γ • (1 : Sq κ))
      (sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hsplit.symm))
  rwa [heq] at hu

end TR03.Reverse
