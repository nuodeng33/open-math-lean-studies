module

public import TensorFrontiers.TR19.Reduction.Gain
public import TensorFrontiers.TR19.Reduction.Sharp
public import TensorFrontiers.TR19.Quaternion.Bridge

/-! Detect extremal odd square tensors by every prefix contraction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction


abbrev allowance (k p : ℕ) : ℝ := k * (p - 1 : ℝ) + 1

def TightPrefix (L : List ℕ) (k p : ℕ) : Prop :=
  ∃ A : Index (shape L) → Family k p,
    ∀ x, unitInputs (shape L) x → Tight (value (shape L) A x)

theorem tensor_value {n : Fin d → ℕ} (A : Index n → Family k p) (x : Inputs n) :
    value n (fun i => tensor (A i)) x = tensor (value n A x) := by
  have he (i : Fin k) (j r : Fin p) :
      value n A x i j r = ∑ u, coord x u * A u i j r := by
    simp only [value,Finset.sum_apply,Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  funext b
  exact (show value n (fun i => tensor (A i)) x b =
      ∑ u, coord x u * A u (b 0) (b 1) (b 2) by
    simp only [value,tensor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]).trans
    (he (b 0) (b 1) (b 2)).symm

theorem allowance_bound (hk : 0 < k) (hp : Odd p) (T : Tensor ![k,p,p])
    (h : spectral ![k,p,p] T ≤ 1) : frobSq ![k,p,p] T ≤ allowance k p := by
  have hn := Square.dims_pos hk hp.pos
  have hb : spectral ![k,p,p] T ^ 2 ≤ 1 := pow_le_one₀ (spectral_nonneg _ hn T) h
  exact (Square.frobSq_le_odd hk hp T).trans
    (mul_le_of_le_one_right (limit_pos k hp.pos).le hb)

theorem tight_iff (hk : 0 < k) (hp : 0 < p) (A : Family k p) :
    Tight A ↔ spectral ![k,p,p] (tensor A) ≤ 1 ∧
      frobSq ![k,p,p] (tensor A) = allowance k p := by
  rw [frobSq_tensor]
  constructor
  · exact fun h => ⟨Square.spectral_le_one hk hp h.1, h.2⟩
  rintro ⟨hs,hw⟩
  refine ⟨?_,hw⟩
  intro v hv y
  have he := controls_spectral hk hp A v hv y
  have hi : spectral ![k,p,p] (tensor A) ^ 2 ≤ 1 :=
    pow_le_one₀ (spectral_nonneg _ (Square.dims_pos hk hp) _) hs
  exact he.trans (mul_le_mul_of_nonneg_right hi (vs_nonneg y))

theorem tightPrefix_iff (L : List ℕ) (hL : ∀ i ∈ L, 0 < i) (hk : 0 < k) (hp : Odd p) :
    TightPrefix L k p ↔ tau (prependMany L ![k,p,p]) =
      1 / Real.sqrt (L.prod * allowance k p) := by
  have he := (sharp L hL (Square.dims_pos hk hp.pos)
    (limit_pos k hp.pos) (allowance_bound hk hp)).2
  rw [he]
  constructor
  · rintro ⟨A,hA⟩
    refine ⟨fun i => tensor (A i), fun x hx => ?_⟩
    rw [tensor_value]
    exact (tight_iff hk hp.pos _).mp (hA x hx)
  · rintro ⟨A,hA⟩
    choose f h using fun i => Square.exists_family (A i)
    have he' : A = fun i => tensor (f i) := funext h
    subst A
    refine ⟨f, fun x hx => (tight_iff hk hp.pos _).mpr ?_⟩
    rw [← tensor_value]
    exact hA _ hx

end Reduction

end TensorFrontiers.TR19
