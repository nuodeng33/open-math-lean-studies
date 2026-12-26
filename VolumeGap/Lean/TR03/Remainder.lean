module

public import TR03.PredictionBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The trace of the discarded spectral tail pays for the common shift. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {k : ℕ} {l u : ι → ℝ} {S : Finset ι}

theorem remaining_mass (hl : Positive l) (hs : S.Nonempty)
    (hs' : ∀ i ∈ Sᶜ, ∀ j ∈ S, l i ≤ l j)
    (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1) (hm : ∑ i, u i ≤ S.card) :
    ∑ i ∈ Sᶜ, l i ≤ ∑ i, (1-u i)*l i := by
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image l hs
  have h₀ (i : ι) (_ : i ∈ S) : 0 ≤ (1-u i) := sub_nonneg.mpr (hu' i)
  have h₁ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmin i hi) (h₀ i hi)
  have h₂ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hs' i hi j hj) (hu i)
  rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at h₁
  rw [← sum_mul] at h₂
  rw [← sum_add_sum_compl S] at hm ⊢
  simp only [sub_mul,one_mul,sum_sub_distrib]
  simp only [sub_mul,one_mul,sum_sub_distrib] at h₁
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hm (hl j).le]

theorem tail_le_err (hl : Positive l) (hs : S.Nonempty) (hk : k ≤ S.card)
    (hs' : ∀ i ∈ Sᶜ, ∀ j ∈ S, l i ≤ l j) (V : Ortho ι) (I : Pick ι k) :
    ∑ i ∈ Sᶜ, l i ≤ err (gram l V) I.val := by
  let K := gram l V
  have hK : K.PosDef := gram_pos hl V
  let B := K - residual K I.val
  have hB : B.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    change (K-residual K I.val)ᵀ = _
    rw [transpose_sub,transpose_pd hK,residual_symm hK]
  have hd : K - B = residual K I.val := sub_sub_cancel _ _
  have hr : B.rank ≤ k := by
    unfold B
    rw [residual_eq,sub_sub_cancel]
    refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
    rw [Fintype.card_coe,I.property]
  have he : (K-B).PosSemidef := by rw [hd]; exact residual_psd hK I.val
  obtain ⟨u,hu,hu',hU,hc⟩ := spectral_prices V hB he
  have hm : ∑ i, u i ≤ S.card := hU.le.trans (Nat.cast_le.mpr (hr.trans hk))
  exact (remaining_mass hl hs hs' hu hu' hm).trans (hc.trans_eq (congrArg Matrix.trace hd))

theorem Reads.total {K C : Sq ι} {H G : Sq κ} {U : Matrix ι κ ℝ}
    {I : Finset ι} {L J : Finset κ} {D : Matrix κ I ℝ} {a : ℝ}
    (h : Reads K C H U I L J D a) (hK : K.PosDef) (hG : G.PosDef)
    (hg : G = H + a • (1 : Sq κ)) (ha : 0 ≤ a)
    (hm : 2*k = Fintype.card κ) (hk : 0 < k)
    (hc : L.card + 2*J.card ≤ k) (he : 6*(k:ℝ)*a ≤ err K I) :
    ∃ T : Pick κ k, err G T.val ≤ (8/3:ℝ)*err K I := by
  obtain ⟨Q,hQ,ht,hb⟩ := h.discard hK hG hg ha
  have hl : L.card ≤ k := by omega
  have hh : 2*Q.trace ≤ ((k - L.card : ℕ):ℝ) := by
    have hj : 2*(J.card : ℝ) ≤ ((k-L.card : ℕ):ℝ) :=
      by exact_mod_cast (show 2*J.card ≤ k-L.card by omega)
    linarith
  obtain ⟨T,_,hu⟩ := extend_balanced hG hm hk L hl Q hQ hh
  refine ⟨T,?_⟩
  have hp : (Lᶜ.card : ℝ) ≤ 2*k := by exact_mod_cast ((card_le_univ _).trans_eq hm.symm)
  linarith only [hu,hb,he,mul_le_mul_of_nonneg_left hp ha]

end TR03
