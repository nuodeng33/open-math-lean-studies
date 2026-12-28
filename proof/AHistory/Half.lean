module

public import AHistory.ProductSpace

/-! Moving an octic in its old space and completing the square modulo six lower rows. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma high_move (hp : p.Monic) (hq : (p-q).natDegree < p.natDegree) :
    q.Monic ∧ q.natDegree = p.natDegree := by
  have hd := natDegree_sub_eq_left_of_natDegree_lt hq
  rw [sub_sub_cancel] at hd
  refine ⟨?_,hd⟩
  have he := coeff_eq_zero_of_natDegree_lt hq
  rw [coeff_sub,hp.coeff_natDegree] at he
  rw [Monic.def,← coeff_natDegree,hd]
  exact (sub_eq_zero.mp he).symm

lemma Tower.change (t : Tower V b H) (hp : p-H ∈ E₂ b) : Tower V b p := by
  have eq := t.eq.trans (sameRow hp).symm
  have ht := E₂_cap b _ hp
  have hd := t.degree
  obtain ⟨hm,hp'⟩ := high_move t.monic (show (H-p).natDegree < H.natDegree by
    rw [← neg_sub p H,natDegree_neg];omega)
  refine ⟨eq,hm,hp'.trans hd,?_⟩
  have mem : p ∈ addRow (E₂ b) H := by rw [←sameRow hp];exact newRow _ _
  exact (high_prev (E₂_cap _) mem (by omega) hm t.monic).trans t.tilt

lemma double_half (r : ℝ) : 2*C (r/2) = C r := by
  have h := congrArg (C : ℝ →+* ℝ[X]) (show 2*(r/2)=r by ring)
  rwa [map_mul,map_ofNat] at h

lemma Tower.half (t : Tower V b H) (h : M-H^2 ∈ mid b H) :
    ∃ S : ℝ[X], Tower V b S ∧ S-H ∈ E₂ b ∧ M-S^2 ∈ ABCCommon.thin b := by
  obtain ⟨A,hA,low⟩ := h
  let r : ℝ := 1/2
  have id : H+r • A-H ∈ E₂ b := by simpa using (E₂ b).smul_mem r hA
  refine ⟨_,t.change id,id,?_⟩
  have he : M-(H+r • A)^2 = M-H^2-H*A - (r^2) • (A*A) := by
    have he : 2*C r = 1 := (double_half 1).trans C_1
    simp only [smul_eq_C_mul,map_pow]
    linear_combination -(H*A)*he
  rw [he]
  exact (ABCCommon.thin b).sub_mem low ((ABCCommon.thin b).smul_mem _ (thin_mul hA hA))

lemma Tower.shift (t : Tower V b H) (h : M-H^2 ∈ ABCCommon.thin b) :
    ∃ S : ℝ[X], Tower V b S ∧ S-H ∈ E₂ b ∧ (M-S^2).natDegree ≤ 6 := by
  let r := (M-H^2).coeff 8
  have id : H+C (r/2)-H ∈ E₂ b := by simpa using E₂_constant b (r/2)
  refine ⟨_,t.change id,id,?_⟩
  have he : M-(H+C (r/2))^2 = (M-H^2-r • H)-C ((r/2)^2) := by
    simp only [smul_eq_C_mul,map_pow]
    linear_combination -H * double_half r
  rw [he]
  exact (natDegree_sub_le ..).trans (max_le (thin_lower t h) (by simp))

end
end MultiplicationBudget.ABCCommon
