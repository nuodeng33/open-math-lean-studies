module

public import AScalar.Path

/-! MEAN-PAIR §4. One input translation centers both the quartic line and every following monic pivot. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}

lemma move_early (t : ℝ) : PairPrefix.move t E₁ = E₁ := by
  apply le_antisymm
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := Submodule.mem_map.mp hf
    apply quadratic_mem
    rw [natDegree_taylor]
    exact cap_one _ hg
  intro f hf
  refine Submodule.mem_map.mpr ⟨taylor (-t) f,quadratic_mem ?_,?_⟩
  · rw [natDegree_taylor]
    exact cap_one _ hf
  rw [taylor_taylor,add_neg_cancel,taylor_zero]

lemma fourth_move (b : ℝ) : PairPrefix.move (-(b/4)) (E₂ b) = E := by
  let F := taylor (-(b/4)) (curved b)
  have h : PairPrefix.Head 4 F := by
    have h₁ := PairPrefix.unit_shift (by decide) (curved_top b).2 (curved_top b).1
    rw [curved_prev] at h₁
    norm_num at h₁
    exact h₁
  have he : F-X^4 ∈ E₁ := by
    apply quadratic_mem
    have ht := h.top
    have hn : F.coeff 3 = 0 := h.center
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_sub,coeff_X_pow]
    by_cases hs : i ≤ 4
    · interval_cases i <;> norm_num [ht,hn]
    rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by omega : 4 < i)),
      ite_eq_right (by omega),sub_zero]
  rw [E₂,PairPrefix.move_extend,move_early]
  exact sameRow he

lemma tower_move (h : Tower U b H) :
    PairPrefix.move (-(b/4)) U = addRow E (taylor (-(b/4)) H) ∧
    Centered 8 (taylor (-(b/4)) H) := by
  refine ⟨by rw [h.eq,PairPrefix.move_extend,fourth_move],?_⟩
  have h₁ := PairPrefix.unit_shift (by decide) h.degree h.monic
  rw [h.tilt,show -(2*b/(↑(8:ℕ):ℝ)) = -(b/4) by norm_num;ring] at h₁
  exact ⟨.of_monic h₁.monic h₁.degree,h₁.center⟩

theorem Path.center (h : Path p) : ∃ t : ℝ, FromE (taylor t p) := by
  obtain ⟨hp,U,V,W,Y,h₃,h₄,h₅,h₆,hy⟩ := h
  have hu : ∃ f ∈ U, f.natDegree = 8 := by
    obtain ⟨x,hx,_,_,_,_,hx',_⟩ := h₄
    exact ⟨x,hx,hx'⟩
  obtain ⟨f,hf,hd⟩ := hu
  obtain ⟨b,H,t⟩ := three_tower h₃ hf (by omega)
  obtain ⟨eq,hh⟩ := tower_move t
  have h₁ := moved_via (-(b/4)) h₄
  rw [eq] at h₁
  exact ⟨_,(natDegree_taylor ..).trans hp,_,_,_,_,hh,h₁,
    moved_via _ h₅,moved_via _ h₆,PairPrefix.move_row _ hy⟩

end
end MultiplicationBudget.AScalar
