module

public import TensorFrontiers.TR10.HighDegree.Evaluation

/-! Maximal-minor frames of a finite span and their uniform coefficient bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

def block {ι : Type} (g : ι → Space r) (c : Fin r → ι) : Sq r :=
  Matrix.of fun i j => g (c j) i

theorem mat_sum (B : Sq r) (x : Space r) :
    B *ᵥ x = ∑ j, x j • B.col j := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem det_frame {ι : Type} (g : ι → Space r)
    (h : Submodule.span ℂ (Set.range g) = ⊤) :
    ∃ c : Fin r → ι, (block g c).det ≠ 0 := by
  obtain ⟨κ, a, _, he, hi⟩ := exists_linearIndependent' ℂ g
  have hf : Finite κ := hi.finite
  let _ := Fintype.ofFinite κ
  let b : Basis κ ℂ (Space r) := Basis.mk hi (by rw [he, h])
  have hκ : Fintype.card κ = r := by
    rw [← finrank_eq_card_basis b, finrank_pi, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hκ).symm
  refine ⟨a ∘ e, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  rw [mat_sum, mat_sum] at hxy
  exact funext (Fintype.linearIndependent_iffₛ.mp (hi.comp e e.injective) x y hxy)

theorem block_col {ι : Type} (g : ι → Space r) (c : Fin r → ι) (j : Fin r) :
    (block g c).col j = g (c j) := rfl

theorem basis_expansion (v : Space r) :
    ∑ j, v j • (Pi.single j (1 : ℂ) : Space r) = v := by
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem unitspan {P : Submodule ℂ (Space r)}
    (h : ∀ j, (Pi.single j (1 : ℂ) : Space r) ∈ P) : P = ⊤ := by
  apply top_unique
  intro v _
  rw [← basis_expansion v]
  exact P.sum_mem fun j _ => P.smul_mem _ (h j)

def Normal (E : Table d n r) (c : Fin r → Word d n) : Prop :=
  ∀ j, E (c j) = Pi.single j 1

theorem Normal.total {E : Table d n r} {c : Fin r → Word d n} (h : Normal E c) :
    Submodule.span ℂ (Set.range (packet E)) = ⊤ := by
  apply unitspan
  intro j
  exact Submodule.subset_span ⟨basisWord (c j), (packet_basis _ _).trans (h j)⟩

theorem max_frame (g : Table d n r) (h : Submodule.span ℂ (Set.range g) = ⊤) :
    ∃ c : Fin r → Word d n, (block g c).det ≠ 0 ∧
      Normal (fun w => (block g c)⁻¹ *ᵥ g w) c ∧
      ‖(fun w => (block g c)⁻¹ *ᵥ g w)‖ ≤ 1 := by
  obtain ⟨c₀, h₀⟩ := det_frame g h
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image univ (fun c => ‖(block g c).det‖)
    ⟨c₀, mem_univ _⟩
  let B := block g c
  have hB : B.det ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (norm_pos_iff.mpr h₀) (hc c₀ (mem_univ _)))
  refine ⟨c, hB, ?_, ?_⟩
  · intro j
    change B⁻¹ *ᵥ B.col j = _
    rw [← Matrix.mulVec_single_one, mulVec_mulVec, nonsing_inv_mul B
      (isUnit_iff_ne_zero.mpr hB), one_mulVec]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro w
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have hcol : B.updateCol j (g w) = block g (Function.update c j w) := by
    ext i l
    by_cases hl : l = j
    · simp [hl, block]
    simp [hl, B, block]
  change ‖(B⁻¹ *ᵥ g w) j‖ ≤ 1
  rw [Matrix.inv_def, smul_mulVec, ← cramer_eq_adjugate_mulVec,
    Pi.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, cramer_apply, hcol,
    norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hB), mul_one]
  exact hc _ (mem_univ _)

theorem cp_from_frame (A : Factors d n r) (c : Fin r → Word d n)
    (h : (block (columns A) c).det ≠ 0) (w : Word d n) :
    (fun j => cp A (c j)) ⬝ᵥ ((block (columns A) c)⁻¹ *ᵥ columns A w) = cp A w := by
  let B := block (columns A) c
  have he : (fun j => cp A (c j)) = (1 : Space r) ᵥ* B := by
    funext j
    simp [cp, vecMul, dotProduct, B, block, columns]
  rw [he, dotProduct_mulVec, vecMul_vecMul, mul_nonsing_inv B (isUnit_iff_ne_zero.mpr h),
    vecMul_one]
  simp [dotProduct, columns, cp]

end TensorFrontiers.TR10.HighDegree
