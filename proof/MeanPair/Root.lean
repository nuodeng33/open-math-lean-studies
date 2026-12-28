module

public import MeanPair.Top

/-! MEAN-PAIR. A finite real square-root jet through drop eight and its uniqueness. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

def improveRoot (i : ℕ) (M S : ℝ[X]) :=
  S + C ((M-S^2).coeff (8+i) / 2) * X^i

def partialRoot (M : ℝ[X]) : ℕ → ℝ[X]
  | 0 => X^8
  | i+1 => improveRoot (7-i) M (partialRoot M i)

def octic (M : ℝ[X]) := partialRoot M 8

lemma step_root (hs : Top 8 S) (hi : i < 8)
    (hp : (M-S^2).natDegree ≤ 8+i) :
    Top 8 (improveRoot i M S) ∧ (M-(improveRoot i M S)^2).natDegree ≤ 7+i := by
  let u := (M-S^2).coeff (8+i) / 2
  have hu : (C u * X^i).natDegree ≤ i :=
    (natDegree_C_mul_le ..).trans (natDegree_X_pow _).le
  refine ⟨hs.plus (hu.trans_lt hi),?_⟩
  have hq : ((C u * X^i)^2).natDegree < 8+i := by rw [natDegree_pow];omega
  have hm : (C (2*u) * (S*X^i)).natDegree ≤ 8+i := (natDegree_C_mul_le ..).trans
    (natDegree_mul_le.trans (Nat.add_le_add hs.cap (natDegree_X_pow _).le))
  rw [show M-(improveRoot i M S)^2 =
      M-S^2-C (2*u) * (S*X^i) - (C u * X^i)^2 by
    unfold improveRoot u
    rw [map_mul,map_ofNat]
    ring]
  apply reduce_row
  · rw [show 7+i+1=8+i by omega]
    exact (natDegree_sub_le ..).trans
      (max_le ((natDegree_sub_le ..).trans (max_le hp hm)) hq.le)
  rw [show 7+i+1=8+i by omega,coeff_sub,coeff_sub,coeff_eq_zero_of_natDegree_lt hq,
    coeff_C_mul,coeff_mul_X_pow,hs.coeff]
  unfold u
  ring

lemma partialRoot_spec (h : Top 16 M) (hn : n ≤ 8) :
    Top 8 (partialRoot M n) ∧ (M-(partialRoot M n)^2).natDegree ≤ 15-n := by
  induction n with
  | zero =>
    have hm : Top 8 (X^8) := .of_monic (monic_X_pow _) (natDegree_X_pow _)
    refine ⟨hm,reduce_row ((natDegree_sub_le ..).trans (max_le h.cap hm.square.cap)) ?_⟩
    exact (coeff_sub ..).trans (by rw [h.coeff,sub_eq_zero];exact hm.square.coeff.symm)
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    rw [partialRoot,show 15-(n+1)=7+(7-n) by omega]
    exact step_root ha (by omega) (hb.trans (by omega))

lemma octic_spec (h : Top 16 M) :
    Top 8 (octic M) ∧ (M-(octic M)^2).natDegree ≤ 7 :=
  partialRoot_spec h (n := 8) (by decide)

lemma octic_center (h : Centered 16 M) : Centered 8 (octic M) := by
  obtain ⟨hs,h₁⟩ := octic_spec h.toTop
  have he := equal_rows (h₁.trans_lt (show 7 < 8+8-1 by decide))
  rw [h.center,sq,hs.second hs (by decide) (by decide)] at he
  exact ⟨hs,by linarith⟩

lemma octic_unique (h : Top 16 M) (hs : Top 8 S) (he : (M-S^2).natDegree ≤ 7) :
    octic M = S := by
  obtain ⟨ht,hu⟩ := octic_spec h
  have hc : (octic M+S).coeff 8 ≠ 0 := by rw [coeff_add,ht.coeff,hs.coeff];norm_num
  have hl : 8 ≤ (octic M+S).natDegree := le_of_not_gt fun hn =>
    hc (coeff_eq_zero_of_natDegree_lt hn)
  have hne : octic M+S ≠ 0 := by intro eq;rw [eq,coeff_zero] at hc;contradiction
  by_contra ne
  have hb := (natDegree_sub_le _ _).trans (max_le he hu)
  rw [show M-S^2-(M-(octic M)^2) = (octic M+S)*(octic M-S) by ring,
    natDegree_mul hne (sub_ne_zero.mpr ne)] at hb
  omega

end
end MultiplicationBudget.MeanPair
