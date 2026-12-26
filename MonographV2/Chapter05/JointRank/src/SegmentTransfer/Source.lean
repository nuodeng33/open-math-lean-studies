import SegmentTransfer.Residues

/-! At a source copy the available prefix of the register list spans the
whole prefix in that residue, independently of the other copies. -/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
open Polynomial Circuit Segment TemplateCore TemplateVerify
noncomputable section

variable {m : ℕ} {i : Fin 8} {spec : TemplateSpec}

variable {a b : ℝ} {r : Fin (M m i)}

lemma source_chain (_h : Setup m i) (cert : TemplateCert i) (hr : theta a b r.val = 1)
    (k : ℕ) (c : Fin (S m)) :
    baseVal (chainReg m i cert.spec a b k c r) =
      baseVal (chainReg m i cert.spec 0 1 k c r) := by
  induction k with
  | zero =>
    rw [chainReg, chainReg]
    split_ifs with hc
    · have hj : c.val / J m i < cert.spec.u := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have ht : cert.spec.Ns ⟨5,by decide⟩ + c.val / J m i < cert.spec.N :=
        cert.wf.2.2.2.2 _ hj
      dsimp only
      rw [baseVal_tmplReg_eq_evalV cert.wf hr _ _ ht,
        baseVal_tmplReg_eq_evalV cert.wf (theta_zero_one _) _ _ ht]
    · rfl
  | succ k ih =>
    by_cases hk : k < stop m
    · rw [value_chain_step _ _ _ hk, value_chain_step _ _ _ hk, ih]
      simp only [layerA,layerD,hr,theta_zero_one]
    · rw [chainReg,dite_eq_right hk,chainReg,dite_eq_right hk]

lemma reg_residue {d : ℕ} (hd : n₇ m i ≤ d) :
    (d - n₇ m i) % A m i % M m i = d % M m i := by
  rw [Nat.mod_mod_of_dvd _ (repeats_dvd_A m i)]
  have he := congrArg (· % M m i) (Nat.sub_add_cancel hd)
  rwa [Nat.add_mod, Nat.mod_eq_zero_of_dvd (repeats_dvd_n7 m i), add_zero, Nat.mod_mod] at he

lemma source_reg (h : Setup m i) (cert : TemplateCert i) (hr : theta a b r.val = 1)
    (d : ℕ) (hd : d % M m i = r.val) :
    baseVal (allReg m i cert.spec a b d) = baseVal (allReg m i cert.spec 0 1 d) := by
  unfold allReg
  split_ifs with hd7 h₀ ha
  · have ht : d / M₀ m i < cert.spec.N := by
      rw [cert.N_eq]
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hd7)
    have hr' : theta a b (d % repeats m i) = 1 := hd.symm ▸ hr
    rw [baseVal_tmplReg_eq_evalV cert.wf hr' _ _ ht,
      baseVal_tmplReg_eq_evalV cert.wf (theta_zero_one _) _ _ ht]
  · rfl
  · apply source_chain h cert
    change theta a b ((d - n₇ m i) % A m i % M m i) = 1
    rw [reg_residue (le_of_not_gt hd7),hd,hr]
  · rfl

lemma jump_next (h : Setup m i) {k : ℕ} (hk : k < stop m) (c : Fin (S m))
    (ht : K m ≤ k) :
    nAt m i (7+k+1) ≤ jumpGamma m i c ⟨k-K m,by have := K_stop h; omega⟩ := by
  let t : Fin (tail m) := ⟨k-K m,by have := K_stop h; omega⟩
  refine (nAt_succ_le_eAt m i (by omega : 7 ≤ 7+k)).trans ?_
  have hx : chunkPieceW m i c.val t.succ = e m i k := by
    rw [e_step]
    simp only [chunkPieceW,Fin.val_succ,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    congr 1
    exact Nat.add_sub_of_le ht
  exact hx.symm.le.trans (h.jump_ge c t)

set_option maxHeartbeats 1200000 in
lemma source_tail_zero (h : Setup m i) (spec : TemplateSpec) (k : ℕ) (t : Fin (U m i))
    (ht : n m i k ≤ t.val) (d : ℕ) (hd : d < n m i k) :
    (baseVal (allReg m i spec 0 1 t.val)).coeff d = 0 := by
  have h7 : n₇ m i ≤ t.val := by rw [n_eq] at ht; omega
  have hA : 0 < A m i := Nat.mul_pos (S_pos m) (M_pos h)
  let k' := (t.val - n₇ m i) / A m i
  have hk' : k' < stop m := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm]
    have ht' := t.isLt
    unfold U at ht'
    unfold stop
    omega
  have hk : k ≤ k' := (Nat.le_div_iff_mul_le hA).mpr (by rw [n_eq] at ht; omega)
  have hn : d < nAt m i (7 + k') := hd.trans_le (n_mono hk)
  have hsmall : ∀ (c : Fin (S m)) (l : Fin (M m i)),
      (baseVal (chainReg m i spec 0 1 (k'+1) c l)).coeff d = 0 := by
    intro c l
    have hl : d < nAt m i (7+k'+1) :=
      by rw [nAt_succ m i (by omega : 7 ≤ 7+k')]; exact hn.trans_le (Nat.le_add_right _ _)
    exact (coeff_baseVal_chainReg_one_lt (spec := spec) hk' c l (theta_zero_one l.val)
      (jump_next h hk' c) hl).trans
      (ite_eq_right (ne_of_lt (hn.trans_le (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
  unfold allReg
  rw [ite_eq_right (not_lt_of_ge h7),dite_eq_left hA]
  exact hsmall _ _

abbrev Weights (m : ℕ) (i : Fin 8) := Fin (U m i) → ℝ

def fromCopy (r : Fin (M m i)) (w : Weights m i) (t : Fin (U m i)) :=
  if t.val % M m i = r.val then w t else 0

def linearRead (spec : TemplateSpec) (a b : ℝ) (r : Fin (M m i))
    (k : ℕ) (w : Weights m i) : ℝ[X] :=
  ∑ t : Fin (U m i), if t.val < n m i k then
    C (fromCopy r w t) * baseVal (allReg m i spec a b t.val)
    else 0

lemma source_span (h : Setup m i) (cert : TemplateCert i) (hr : theta a b r.val = 1)
    (k : ℕ) (hk : k ≤ stop m) (y : ℕ → ℝ) :
    ∃ w : Weights m i, ∀ d < n m i k, d % M m i = r.val →
      (linearRead cert.spec a b r k w).coeff d = y d := by
  obtain ⟨w,hw⟩ := allReg_span_at_one cert h cert.N_eq
    (fun k _ hk c => jump_next h hk c (by assumption))
    (fun ha hab _ => jrf_nAt_mono m i ha hab)
    (fun _ _ => nAt_succ m i (by omega)) (nAt_seven m i)
    (cert.N_eq.symm ▸ N_pos i) (S_pos m) (by have := h.room.depth_lower; omega)
    (fun d => y d.val)
  refine ⟨w,fun d hd hd' => ?_⟩
  have hdu : d < U m i := hd.trans_le ((n_mono hk).trans_eq (n_stop m i))
  refine Eq.trans ?_ (hw ⟨d,hdu⟩)
  unfold linearRead
  rw [finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  by_cases ht : t.val < n m i k
  · rw [ite_eq_left ht, coeff_C_mul, coeff_C_mul]
    unfold fromCopy
    by_cases htr : t.val % M m i = r.val
    · rw [ite_eq_left htr,source_reg h cert hr _ htr]
    · have hzero := (value_reg h cert.spec 0 1 t.val).coeff_zero
        (show d % M m i ≠ t.val % M m i from fun he => htr (he.symm.trans hd'))
      rw [ite_eq_right htr,zero_mul,hzero,mul_zero]
  · rw [ite_eq_right ht, coeff_zero, coeff_C_mul, source_tail_zero h _ k t (le_of_not_gt ht) d hd,
      mul_zero]

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
