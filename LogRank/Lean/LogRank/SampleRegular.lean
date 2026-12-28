module

public import LogRank.SampleEntropy

/-! Simultaneous restriction for contractions of unit-ball input lists. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

theorem Best.regular [DecidableEq I] (h : Best K w U) (hK : 0 < K)
    (hw : ∀ y, w y ⬝ᵥ w y = 1) (hu : U.Nonempty) :
    Regular K w U := by
  refine ⟨hu,?_⟩
  intro J _ D hd V hs hv
  have h₁ := test_gap (spectrum w U) (spectrum w V) D hd
  have h₂ := gap_bill (spectrum w U) (spectrum w V) hu hv hs hw
  have h₃ := h.score_bound hK hw hu hs hv
  have h₄ := h.lower hu hs hv
  rw [mul_div_assoc,add_div]
  linarith only [h₁,h₂,h₃,h₄]

def pad (w : Y → I → ℝ) (y : Y) : Option I → ℝ :=
  fun i => i.elim (√(1 - w y ⬝ᵥ w y)) (w y)

theorem pad_unit (hw : ∀ y, w y ⬝ᵥ w y ≤ 1) (y : Y) :
    pad w y ⬝ᵥ pad w y = 1 := by
  rw [dotProduct,Fintype.sum_option]
  change √(1 - w y ⬝ᵥ w y) * √(1 - w y ⬝ᵥ w y) + w y ⬝ᵥ w y = _
  rw [mul_self_sqrt (sub_nonneg.mpr (hw y)),sub_add_cancel]

def forget (D : Matrix J I ℝ) : Matrix J (Option I) ℝ :=
  Matrix.of fun j i => i.elim 0 (D j)

theorem forget_test (D : Matrix J I ℝ) (v : Option I → ℝ) :
    test (forget D) v = test D (fun i => v (some i)) := by
  have he : forget D *ᵥ v = D *ᵥ (fun i => v (some i)) := by
    ext i
    simp [forget,mulVec,dotProduct,Fintype.sum_option]
  rw [test,test,he]

theorem Contractive.forget {D : Matrix J I ℝ} (h : Contractive D) :
    Contractive (Moment.forget D) := by
  intro v
  rw [forget_test]
  apply (h _).trans
  simp only [dotProduct,Fintype.sum_option]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

theorem Regular.unpad (h : Regular K (pad w) U) : Regular K w U := by
  refine ⟨h.1,?_⟩
  intro J _ D hd V hs hv
  have he := h.2 _ hd.forget V hs hv
  simp only [forget_test] at he
  exact he

theorem sample_regular (hK : 1 < K) (hT : T.Nonempty) (hw : ∀ i, w i ⬝ᵥ w i ≤ 1) :
    ∃ U ⊆ T, log ((T.card : ℝ) / U.card) ≤ K * log (Fintype.card I + 1)
      ∧ Regular K w U := by
  classical
  have hk : 0 < K := zero_lt_one.trans hK
  obtain ⟨U,hs,hu,hc,h⟩ := best_exists hk hT (pad_unit hw)
  rw [Fintype.card_option,Nat.cast_add,Nat.cast_one] at hc
  exact ⟨U,hs,hc,(h.regular hk (pad_unit hw) hu).unpad⟩

end LogRank.Moment
