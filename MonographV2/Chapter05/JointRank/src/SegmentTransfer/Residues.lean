import SegmentTransfer.Pieces

/-! Each off-diagonal direction propagates its source residue throughout
the target copy. This is a support assertion for *all* parameter values. -/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
open Polynomial Circuit Segment TemplateCore TemplateVerify
noncomputable section

variable {m : ℕ} {i : Fin 8} {spec : TemplateSpec}

lemma tan_sum {σ ι : Type*} [Fintype σ] (v : Point σ) (s : Finset ι)
    (p : ι → (Param σ)[X]) :
    tangent (∑ a ∈ s, p a) v = ∑ a ∈ s, tangent (p a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => ext d; simp [coeff_tangent,slope_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tangent_add, ih]

lemma val_sum {σ ι : Type*} (s : Finset ι) (p : ι → (Param σ)[X]) :
    baseVal (∑ a ∈ s, p a) = ∑ a ∈ s, baseVal (p a) := by
  unfold baseVal; rw [Polynomial.map_sum]

lemma tan_zero {σ : Type*} [Fintype σ] (v : Point σ) : tangent (0 : (Param σ)[X]) v = 0 := by
  ext d; simp [coeff_tangent, slope_zero]

lemma tan_var {σ : Type*} [Fintype σ] (j : σ) (p : (Param σ)[X]) (v : Point σ) :
    tangent ((MvPolynomial.X j : Param σ) • p) v = C (v j) * baseVal p := by
  rw [smul_eq_C_mul, tangent_mul]
  have hb : baseVal (C (MvPolynomial.X j : Param σ)) = 0 := by
    ext d; simp [coeff_baseVal, coeff_C]; split_ifs <;> simp
  have ht : tangent (C (MvPolynomial.X j : Param σ)) v = C (v j) := by
    ext d; simp [coeff_tangent, coeff_C]; split_ifs <;> simp [slope_X, slope_zero]
  rw [hb, ht, zero_mul, zero_add, mul_comm]

lemma tan_fixed {σ : Type*} [Fintype σ] (p : ℝ[X]) (q : (Param σ)[X]) (v : Point σ) :
    tangent (liftP p * q) v = p * tangent q v := by
  rw [tangent_mul, baseVal_map_C, tangent_map_C, mul_zero, add_zero]

lemma tan_c {σ : Type*} [Fintype σ] (a : ℝ) (q : (Param σ)[X]) (v : Point σ) :
    tangent (C (MvPolynomial.C a) * q) v = C a * tangent q v := by
  simpa only [liftP,Polynomial.map_C] using tan_fixed (C a) q v

lemma val_c {σ : Type*} (a : ℝ) (q : (Param σ)[X]) :
    baseVal (C (MvPolynomial.C a) * q) = C a * baseVal q := by
  rw [baseVal_mul]
  simp [baseVal]

lemma tan_pow {σ : Type*} [Fintype σ] (d : ℕ) (v : Point σ) :
    tangent ((X : (Param σ)[X]) ^ d) v = 0 := by
  simpa only [Polynomial.map_pow, Polynomial.map_X] using tangent_map_C ((X : ℝ[X]) ^ d) v

def Sparse (M r : ℕ) (active : Prop) (p : ℝ[X]) : Prop :=
  ∀ d, p.coeff d ≠ 0 → active ∧ d % M = r

namespace Sparse
variable {M r : ℕ} {active : Prop} {p q : ℝ[X]}

lemma zero : Sparse M r active 0 := by simp [Sparse]

lemma of_eq_zero (h : p = 0) : Sparse M r active p := by rw [h]; exact zero

lemma coeff_zero (h : Sparse M r active p) {d : ℕ} (hd : d % M ≠ r) :
    p.coeff d = 0 := by
  by_contra he
  exact hd (h d he).2

lemma inactive (h : Sparse M r active p) (hn : ¬active) : p = 0 := by
  ext d
  rw [Polynomial.coeff_zero]
  by_contra he
  exact hn (h d he).1

lemma add (hp : Sparse M r active p) (hq : Sparse M r active q) :
    Sparse M r active (p+q) := by
  intro d hd
  by_cases hp' : p.coeff d = 0
  · exact hq d (by simpa [hp'] using hd)
  · exact hp d hp'

lemma sum {ι : Type*} (s : Finset ι) {f : ι → ℝ[X]} (hf : ∀ j ∈ s, Sparse M r active (f j)) :
    Sparse M r active (∑ j ∈ s, f j) := by
  intro d hd
  rw [finsetSum_coeff] at hd
  obtain ⟨j,hj,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact hf j hj d hne

lemma C_mul (hp : Sparse M r active p) (a : ℝ) : Sparse M r active (C a * p) := by
  intro d hd
  exact hp d (fun he => hd (by rw [coeff_C_mul, he, mul_zero]))

lemma var {s : ℕ} {a : ℝ} (hp : Sparse M s True p)
    (h : a ≠ 0 → active ∧ s = r) : Sparse M r active (C a * p) := by
  by_cases ha : a = 0
  · rw [ha, map_zero, zero_mul]; exact zero
  exact fun d hd => ⟨(h ha).1, ((hp.C_mul a) d hd).2.trans (h ha).2⟩

lemma pow {d : ℕ} (h : d % M = r) : Sparse M r True (X ^ d) := by
  intro k hk
  by_cases he : k = d
  · exact ⟨trivial, he ▸ h⟩
  · exact (hk (by rw [coeff_X_pow,ite_eq_right he])).elim

lemma pow_dvd {d : ℕ} (h : M ∣ d) : Sparse M 0 True (X ^ d) :=
  pow (Nat.mod_eq_zero_of_dvd h)

lemma mul (hp : Sparse M 0 True p) (hq : Sparse M r active q) :
    Sparse M r active (p*q) := by
  intro d hd
  rw [coeff_mul] at hd
  obtain ⟨⟨a,b⟩,hab,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have ha := (hp a (left_ne_zero_of_mul hne)).2
  obtain ⟨h,hb⟩ := hq b (right_ne_zero_of_mul hne)
  have he : a + b = d := Finset.mem_antidiagonal.mp hab
  exact ⟨h,by rw [← he,Nat.add_mod,ha,zero_add,Nat.mod_mod,hb]⟩

lemma comp {a : ℕ} (ha : 0 < a) (hd : M ∣ a) (q : ℝ[X]) :
    Sparse M 0 True (compXpow q a) := by
  intro d h
  have h0 := coeff_compXpow_mul q ha 0 d
  simp only [pow_zero, one_mul, zero_le, true_and, Nat.sub_zero] at h0
  by_cases ht : a ∣ d
  · exact ⟨trivial,Nat.mod_eq_zero_of_dvd (hd.trans ht)⟩
  · exact (h (h0.trans (ite_eq_right ht))).elim

end Sparse

lemma shifts_sparse (h : Setup m i) (spec : TemplateSpec) (a b : ℝ) (l k : ℕ) :
    Sparse (M m i) 0 True (tmplA m i spec a b l k) ∧
    Sparse (M m i) 0 True (tmplD m i spec a b l k) := by
  unfold tmplA tmplD
  constructor <;> apply Sparse.add <;> apply Sparse.C_mul <;>
    exact Sparse.comp (M₀_pos h) (repeats_dvd_M0 m i) _

lemma layerD_sparse (m : ℕ) (i : Fin 8) (a b : ℝ) (k : ℕ) (c : Fin (S m)) (l : ℕ) :
    Sparse (M m i) 0 True (layerD m i a b k c l) := by
  unfold layerD
  split_ifs
  · exact (Sparse.pow_dvd (repeats_dvd_nAt _ _ _)).C_mul _
  · exact ((Sparse.pow_dvd (dvd_add (repeats_dvd_nAt _ _ _) (dvd_mul_left _ _))).C_mul _).add
      ((Sparse.pow_dvd (repeats_dvd_nAt _ _ _)).C_mul _)

lemma layerA_sparse (m : ℕ) (i : Fin 8) (a b : ℝ) (k : ℕ) (c : Fin (S m)) (l : ℕ) :
    Sparse (M m i) 0 True (layerA m i a b k c l) := by
  unfold layerA
  dsimp only
  split_ifs
  · exact ((Sparse.pow_dvd (dvd_add (repeats_dvd_nAt _ _ _) (dvd_mul_left _ _))).C_mul _).add
      ((Sparse.pow_dvd (repeats_dvd_eAt _ _ _)).C_mul _)
  · exact Sparse.pow_dvd (repeats_dvd_jumpGamma _ _ _ _)
  · exact Sparse.zero

set_option maxHeartbeats 1200000 in
lemma value_tmpl (h : Setup m i) (spec : TemplateSpec) (a b : ℝ)
    (j : ℕ) (l : Fin (M m i)) (u : Fin (J m i)) :
    Sparse (M m i) l.val True (baseVal (tmplReg m i spec a b j l u)) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    unfold tmplReg
    dsimp only
    split_ifs with hw hk
    · simp only [baseVal, Polynomial.map_pow, Polynomial.map_X]
      apply Sparse.pow
      have hj := Nat.mod_eq_zero_of_dvd
        (dvd_mul_of_dvd_right (repeats_dvd_M0 m i) j)
      unfold M
      rw [Nat.add_mod _ (j * M₀ m i), hj, add_zero, Nat.mod_mod, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt l.isLt]
    · rw [baseVal_corrected, baseVal_map_C, baseVal_map_C]
      apply Sparse.add
      case' hp => apply Sparse.mul (shifts_sparse h spec a b _ _).1
      case' hq => apply Sparse.mul (shifts_sparse h spec a b _ _).2
      all_goals
        rw [baseVal_add,baseVal_add]
        apply Sparse.add
        · apply Sparse.add
          all_goals
            rw [val_sum]
            apply Sparse.sum
            intro t _
            split_ifs with ht
            · rw [val_c]; exact (ih _ ht).C_mul _
            · exact Sparse.of_eq_zero (by simp [baseVal])
        · rw [val_sum]
          apply Sparse.sum
          intro t _
          split_ifs
          · rw [val_sum]
            apply Sparse.sum
            intro _ _
            rw [val_sum]
            apply Sparse.sum
            intro _ _
            rw [baseVal_smul_X_eq_zero]; exact Sparse.zero
          · exact Sparse.of_eq_zero (by simp [baseVal])
    · exact Sparse.of_eq_zero (by simp [baseVal])

set_option maxHeartbeats 2000000 in
lemma tangent_tmpl (h : Setup m i) (a b : ℝ)
    (v : Ctrl m i spec) (hv : v .eps = 0)
    (l : Fin (M m i)) (u : Fin (J m i)) (r : ℕ) (P : Prop)
    (h₁ : ∀ k j u' t, v (.tmpl1 l u k j u' t) ≠ 0 → P ∧ j.val = r)
    (h₂ : ∀ k j u' t, v (.tmpl2 l u k j u' t) ≠ 0 → P ∧ j.val = r)
    (idx : ℕ) :
    Sparse (M m i) r P (tangent (tmplReg m i spec a b idx l u) v) := by
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    unfold tmplReg
    dsimp only
    split_ifs with hw hk
    · rw [tan_pow]; exact Sparse.zero
    · rw [tangent_corrected_fixed _ _ _ _ hv]
      apply Sparse.add
      case' hp => apply Sparse.mul (shifts_sparse h spec a b _ _).1
      case' hq => apply Sparse.mul (shifts_sparse h spec a b _ _).2
      all_goals
        rw [tangent_add,tangent_add]
        apply Sparse.add
        · apply Sparse.add
          all_goals
            rw [tan_sum]
            apply Sparse.sum
            intro t _
            split_ifs with ht
            · rw [tan_c]; exact (ih _ ht).C_mul _
            · rw [tan_zero]; exact Sparse.zero
        · rw [tan_sum]
          apply Sparse.sum
          intro t _
          split_ifs
          · rw [tan_sum]
            apply Sparse.sum
            intro j _
            rw [tan_sum]
            apply Sparse.sum
            intro u' _
            rw [tan_var]
            apply Sparse.var (value_tmpl h spec a b _ _ _)
            first | exact h₁ _ _ _ _ | exact h₂ _ _ _ _
          · rw [tan_zero]; exact Sparse.zero
    · rw [tan_zero]; exact Sparse.zero

lemma tangent_tmpl_congr (h : Setup m i) (a b : ℝ)
    (v w : Ctrl m i spec) (hv : v .eps = 0) (hw : w .eps = 0)
    (l : Fin (M m i)) (u : Fin (J m i))
    (h₁ : ∀ k j u' t, v (.tmpl1 l u k j u' t) = w (.tmpl1 l u k j u' t))
    (h₂ : ∀ k j u' t, v (.tmpl2 l u k j u' t) = w (.tmpl2 l u k j u' t))
    (idx : ℕ) :
    tangent (tmplReg m i spec a b idx l u) v = tangent (tmplReg m i spec a b idx l u) w := by
  have hz := (tangent_tmpl h a b (v-w) (by simp [hv,hw]) l u 0 False
    (by simp [h₁]) (by simp [h₂]) idx).inactive id
  ext d
  have hd := congrArg (fun p : ℝ[X] => p.coeff d) hz
  simpa only [coeff_tangent, map_sub, coeff_zero, sub_eq_zero] using hd

lemma val_if {σ : Type*} (p : Prop) [Decidable p] (P Q : (Param σ)[X]) :
    baseVal (if p then P else Q) = if p then baseVal P else baseVal Q := by split <;> rfl

lemma val_dite {σ : Type*} (p : Prop) [Decidable p] (P : p → (Param σ)[X]) (Q : ¬p → (Param σ)[X]) :
    baseVal (if h : p then P h else Q h) = if h : p then baseVal (P h) else baseVal (Q h) := by
  split <;> rfl

lemma val_zero {σ : Type*} : baseVal (0 : (Param σ)[X]) = 0 := by simp [baseVal]
lemma val_pow {σ : Type*} (d : ℕ) :
    baseVal ((X : (Param σ)[X]) ^ d) = X ^ d := by simp [baseVal]
lemma val_diag (m : ℕ) (i : Fin 8) (spec : TemplateSpec)
    (c : Fin (S m)) (s : Fin (tail m + 1)) (l : Fin (M m i)) :
    baseVal (diagPiecePoly m i spec c s l) = 0 := by
  simp only [diagPiecePoly, val_sum, val_if, baseVal_smul_X_eq_zero, val_zero, ite_self, Finset.sum_const_zero]

set_option maxHeartbeats 1200000 in
lemma value_chain_step (spec : TemplateSpec) (a b : ℝ) {k : ℕ} (hk : k < stop m)
    (c : Fin (S m)) (l : Fin (M m i)) :
    baseVal (chainReg m i spec a b (k+1) c l) =
      if k < K m then
        layerA m i a b k c l.val *
          (C (theta a b l.val) * X ^ l.val +
            C (1 - theta a b l.val) * baseVal (chainReg m i spec a b k c l))
      else
        layerA m i a b k c l.val * baseVal (chainReg m i spec a b k c l) +
          layerD m i a b k c l.val * X ^ l.val := by
  rw [chainReg,dite_eq_left hk,baseVal_corrected,baseVal_map_C,baseVal_map_C]
  simp only [val_if, val_dite, baseVal_add, val_sum, val_zero, val_c, val_pow, val_diag,
    baseVal_smul_X_eq_zero, ite_self, dite_eq_ite, Finset.sum_const_zero, add_zero]
  split_ifs <;> simp_all only [add_zero, mul_zero]

lemma value_chain (h : Setup m i) (spec : TemplateSpec) (a b : ℝ)
    (k : ℕ) (c : Fin (S m)) (l : Fin (M m i)) :
    Sparse (M m i) l.val True (baseVal (chainReg m i spec a b k c l)) := by
  induction k with
  | zero =>
    rw [chainReg]
    split
    · exact value_tmpl h _ _ _ _ _ _
    · rw [val_zero]; exact Sparse.zero
  | succ k ih =>
    by_cases hk : k < stop m
    · rw [value_chain_step spec a b hk]
      have hx : Sparse (M m i) l.val True (X ^ l.val) := Sparse.pow (Nat.mod_eq_of_lt l.isLt)
      have hA := layerA_sparse m i a b k c l.val
      have hD := layerD_sparse m i a b k c l.val
      split
      · exact hA.mul ((hx.C_mul _).add (ih.C_mul _))
      · exact (hA.mul ih).add (hD.mul hx)
    · rw [chainReg,dite_eq_right hk,val_zero]; exact Sparse.zero

lemma value_reg (h : Setup m i) (spec : TemplateSpec) (a b : ℝ) (r : ℕ) :
    Sparse (M m i) (r % M m i) True (baseVal (allReg m i spec a b r)) := by
  unfold allReg
  split_ifs with hr h₀ hA
  · exact value_tmpl h _ _ _ _ _ _
  · rw [val_zero]; exact Sparse.zero
  · have hmod : (r - n₇ m i) % A m i % M m i = r % M m i := by
      rw [Nat.mod_mod_of_dvd _ (repeats_dvd_A m i)]
      have ht := Nat.sub_add_cancel (le_of_not_gt hr)
      have he := congrArg (· % M m i) ht
      rwa [Nat.add_mod, Nat.mod_eq_zero_of_dvd (repeats_dvd_n7 m i), add_zero, Nat.mod_mod] at he
    have hs := value_chain h spec a b ((r - n₇ m i) / A m i + 1)
      ⟨(r - n₇ m i) % A m i / M m i, Nat.div_lt_of_lt_mul (by
        have := Nat.mod_lt (r - n₇ m i) hA
        unfold A at this
        rwa [mul_comm])⟩
      ⟨(r - n₇ m i) % A m i % M m i, Nat.mod_lt _ (M_pos h)⟩
    exact fun d hd => ⟨trivial, ((hs d hd).2).trans hmod⟩
  · rw [val_zero]; exact Sparse.zero

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
