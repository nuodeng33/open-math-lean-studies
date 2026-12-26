module

public import TensorFrontiers.TR19.Extension.Slices
public import TensorFrontiers.TR19.Quaternion.Bridge
public import TensorFrontiers.TR19.Hurwitz.Isometry

/-! A rectangular grid of square slices gives a four-mode tensor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q : ℕ}

namespace Pairing

open Extension

/-- Contract the leading variable, retaining a pencil in the second one. -/
def blend (M : Fin a → Family k p) (u : Fin a → ℝ) : Family k p :=
  fun j => combine (fun i => M i j) u

/-- A tensor with a contractive pencil at every unit first argument,
and all basis pencils attaining the odd-size energy. -/
def Witness (a k p : ℕ) : Prop :=
  ∃ M : Fin a → Family k p,
    (∀ u, vecSq u = 1 → Controls (blend M u) 1) ∧
    ∀ i, weight (M i) = k * (p - 1 : ℝ) + 1

theorem Witness.init (h : Witness (a + 1) k p) : Witness a k p := by
  obtain ⟨M, hb, hw⟩ := h
  refine ⟨fun i => M i.castSucc, ?_, fun i => hw i.castSucc⟩
  intro u hu
  let w : Fin (a + 1) → ℝ := Fin.snoc u 0
  have hw' : vecSq w = 1 := by
    unfold vecSq at hu ⊢
    rw [Fin.sum_univ_castSucc]
    simpa [w] using hu
  have he : blend (fun i : Fin a => M i.castSucc) u = blend M w := by
    funext j
    unfold blend combine
    rw [Fin.sum_univ_castSucc (fun i => w i • M i j)]
    simp [w]
  rw [he]
  exact hb w hw'

theorem Witness.restrict {b : ℕ} (h : Witness a k p) (hle : b ≤ a) :
    Witness b k p := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih h.init

/-- Retain the indexing of the original tensor model. -/
def assemble (M : Fin a → Family k p) : Tensor ![a,k,p,p] :=
  stack a ![k,p,p] (fun i => tensor (M i))

theorem frobSq_assemble (M : Fin a → Family k p) :
    frobSq ![a,k,p,p] (assemble M) = ∑ i, weight (M i) := by
  unfold assemble
  rw [frobSq_slice a ![k,p,p]]
  simp_rw [slice_stack, frobSq_tensor]

theorem contract_assemble (M : Fin a → Family k p) (u : Fin a → ℝ)
    (x : Inputs ![k,p,p]) :
    contract ![a,k,p,p] (assemble M) (args a ![k,p,p] (u,x)) =
      contract ![k,p,p] (tensor (blend M u)) x := by
  unfold assemble
  rw [contract_slice a ![k,p,p]]
  simp_rw [slice_stack]
  have ht' (j : Fin k) (r s : Fin p) :
      blend M u j r s = ∑ i, u i * M i j r s := by
    simp [blend, combine, Matrix.sum_apply]
  have ht (w : Index ![k,p,p]) :
      tensor (blend M u) w = ∑ i, u i * tensor (M i) w := ht' (w 0) (w 1) (w 2)
  simp only [contract, ht, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem Witness.upper (h : Witness a k p) (ha : 0 < a) (hk : 0 < k) (hp : 0 < p) :
    tau ![a,k,p,p] ≤ 1 / Real.sqrt (a * (k * (p - 1 : ℝ) + 1)) := by
  obtain ⟨M,hb,hw⟩ := h
  have hn := Square.dims_pos hk hp
  have ht := prepend_pos ha hn
  have hs : spectral ![a,k,p,p] (assemble M) ≤ 1 := by
    obtain ⟨z,hz,he⟩ := spectral_attained _ ht (assemble M)
    obtain ⟨⟨u,x⟩,rfl⟩ := (args a ![k,p,p]).surjective z
    obtain ⟨hu,hx⟩ := (unit_args a ![k,p,p] _ _).mp hz
    rw [contract_assemble] at he
    exact he.ge.trans ((abs_contract_le_spectral _ hn _ _ hx).trans
      (Square.spectral_le_one hk hp (hb u hu)))
  have hw' : frobSq ![a,k,p,p] (assemble M) = a * (k * (p - 1 : ℝ) + 1) := by
    rw [frobSq_assemble]
    simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos := mul_pos (Nat.cast_pos.mpr ha : (0:ℝ) < a) (limit_pos k hp)
  have hT := (tau_isGreatest ![a,k,p,p] ht).1 (assemble M)
  rw [hw'] at hT
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hpos)).mpr (hT.trans hs)

end Pairing

end TensorFrontiers.TR19
