module

public import FixedXC.Envelope

/-! Positive row scales for sharing a label across disjoint bands. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

variable {t n k r : ℕ} {K : ℝ}

theorem staircase (hK : 1 < K) (L P R : Fin t → ℝ)
    (hL : ∀ i, 0 < L i) (hl : ∀ i, L i ≤ P i) (hu : ∀ i, P i ≤ R i)
    (hgap : ∀ i j, i < j → K*K*R i ≤ L j) :
    ∃ w : Fin t → ℝ, (∀ i, 0 < w i) ∧ ∀ i j, i < j →
      K * (P j/L j) * w i ≤ w j ∧ K * (R i/P j) * w j ≤ w i := by
  cases t with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ t =>
    have kp : 0 < K := zero_lt_one.trans hK
    have hp (i) := (hL i).trans_le (hl i)
    let w : Fin (t+1) → ℝ := Fin.induction (motive := fun _ => ℝ) 1
      (fun i a => K * (P i.succ / L i.succ) * a)
    have step (i : Fin t) :
        w i.succ = K * (P i.succ / L i.succ) * w i.castSucc := Fin.induction_succ _ _ _
    have wp (i) : 0 < w i := by
      induction i using Fin.induction with
      | zero => exact zero_lt_one
      | succ i hi => rw [step]; exact mul_pos (mul_pos kp (div_pos (hp _) (hL _))) hi
    have wm : Monotone w := by
      refine Fin.monotone_iff_le_succ.mpr ?_
      intro i
      rw [step]
      exact le_mul_of_one_le_left (wp _).le (one_le_mul_of_one_le_of_one_le hK.le
        ((one_le_div (hL _)).mpr (hl _)))
    have bound (i : Fin t) :
        K * R i.castSucc * (w i.succ/P i.succ) ≤ w i.castSucc := by
      rw [step]
      have p := hp i.succ
      have l := hL i.succ
      field_simp
      linarith only [mul_le_mul_of_nonneg_right
        (hgap i.castSucc i.succ Fin.castSucc_lt_succ) (wp i.castSucc).le]
    have wa : Antitone (fun i => w i / P i) := by
      change Monotone (fun i => OrderDual.toDual (w i / P i))
      refine Fin.monotone_iff_le_succ.mpr ?_
      intro i
      change w i.succ / P i.succ ≤ w i.castSucc / P i.castSucc
      rw [le_div_iff₀ (hp _), mul_comm]
      exact (mul_le_mul_of_nonneg_right ((hu _).trans (le_mul_of_one_le_left
        ((hp _).trans_le (hu _)).le hK.le)) (div_pos (wp _) (hp _)).le).trans (bound i)
    refine ⟨w, wp, fun i j hij => ⟨?_,?_⟩⟩
    · cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      | succ j =>
        rw [step]
        exact mul_le_mul_of_nonneg_left (wm (show i ≤ j.castSucc by exact Nat.le_of_lt_succ (show i.val < j.val + 1 from hij)))
          (mul_pos kp (div_pos (hp _) (hL _))).le
    · cases i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
      | cast i =>
        calc
          _ = K * R i.castSucc * (w j / P j) := by ring
          _ ≤ K * R i.castSucc * (w i.succ / P i.succ) :=
            mul_le_mul_of_nonneg_left (wa (show i.succ ≤ j by exact (show i.val + 1 ≤ j.val from hij)))
              (mul_pos kp ((hp _).trans_le (hu _))).le
          _ ≤ w i.castSucc := bound i

variable {A : Fin n → Row r}

theorem Rapid.ratio (h : Rapid (K*K) A) {p q : Fin r} (hpq : p < q)
    {i j : Fin n} (hij : i < j) :
    K*K*(A i q / A i p) ≤ A j q / A j p := by
  have a := h.1 i p
  have b := h.1 j p
  field_simp
  linarith only [h.2 i j hij p q hpq]

theorem Rapid.ratio_mono (h : Rapid (K*K) A) (hK : 1 < K) {p q : Fin r} (hpq : p < q)
    {i j : Fin n} (hij : i < j) : A i q / A i p ≤ A j q / A j p :=
  (le_mul_of_one_le_left (div_pos (h.1 i q) (h.1 i p)).le
    (one_le_mul_of_one_le_of_one_le hK.le hK.le)).trans (h.ratio hpq hij)

end FixedXC
