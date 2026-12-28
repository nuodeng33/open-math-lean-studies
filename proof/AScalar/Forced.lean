module

public import AScalar.Fit

/-! MEAN-PAIR. Uniqueness of the recovered octic and the four-gate space for every guarded 12+4 realization. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


lemma reduced_eq (hs : addRow E H = addRow E Q)
    (hh : Centered 8 H) (hq : Centered 8 Q) : reduced H = reduced Q := by
  have h := high_rep grow_E.cap (show H ∈ addRow E Q by rw [←hs];exact newRow _ _)
    (by rw [hh.toTop.degree];decide) hh.toTop.monic hq.toTop.monic
  have c := grow_E.cap _ h
  have h₃ := PairPrefix.E_cubic h
  rw [coeff_sub,sub_eq_zero] at h₃
  rw [reduced,reduced,equal_rows (c.trans_lt (by decide : 2^2 < 6)),
    equal_rows (c.trans_lt (by decide : 2^2 < 5)),h₃]

lemma via_fits (hh : Centered 8 H) (hm : Centered 16 M) (hd : Centered 12 D)
    (h₄ : Via (addRow E H) 8 4 (addRow (addRow E H) D))
    (h₅ : Via (addRow (addRow E H) D) 12 4 W) (hM : M ∈ W) :
    resR M D = 0 ∧ ∃ J d e z, Centered 8 J ∧ addRow E J = addRow E H ∧ FitsPair J M D d e z := by
  obtain ⟨J,d,e,hJ,hE,hV⟩ := ordinary_four hh h₄
  have hD := newRow (addRow E H) D
  rw [hV] at hD
  have hlow := high_rep (oct_cap hJ) hD (by rw [hd.toTop.degree];decide)
    hd.toTop.monic (mul_high hJ d e).toTop.monic
  rw [←hE] at h₅
  obtain ⟨z,f,a,b,hf,rfl⟩ := ordinary_five hJ hd h₅
  have hcap : Cap (addRow (addRow E J) D) 12 := (oct_cap hJ).add hd.cap
  have hY := hdY (hdF hJ hd hf z) a b
  have hhigh := high_rep hcap hM (by rw [hm.toTop.degree];decide)
    hm.toTop.monic hY.toTop.monic
  obtain ⟨hr,_,_,hfit⟩ := fit_data hJ hm hd (oct_thin hJ hlow) hf hhigh
  exact ⟨hr,J,d,e,z,hJ,hE,hfit⟩

theorem forced_prefix (hm : Centered 16 M) (hd : Centered 12 D)
    (h : MeanPair.via 12 4 H M D) (hg : guarded M D) :
    resR M D = 0 ∧ prefixH M D = reduced H ∧ supplied M D = addRow (addRow E H) D := by
  obtain ⟨hh,h₄,W,h₅,hM⟩ := via_real h
  obtain ⟨hr,J,d,e,z,hJ,hE,hfit⟩ := via_fits hh hm hd h₄ h₅ hM
  obtain ⟨he,hs⟩ := fit_space hJ hfit hg.1
  exact ⟨hr,he.trans (reduced_eq hE hJ hh),by rw [hs,hE]⟩

end
end MultiplicationBudget.AScalar
