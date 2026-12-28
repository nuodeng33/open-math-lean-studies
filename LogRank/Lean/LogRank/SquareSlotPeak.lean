module

public import LogRank.SquareSlotRecurrence

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d N : ℕ} {v f : Key Z d → ℝ}
    {X ε : ℝ}

theorem select_peak (v f : Key Z d → ℝ) (N : ℕ) :
    ∃ X : ℝ, 0 ≤ X ∧ controlled v f N X ∧
      ∃ s ≤ d, ∃ j ≤ N, en (read (stage v j) f s) = wt j * X := by
  let S := range (d+1) ×ˢ range (N+1)
  let w := fun z : ℕ × ℕ => en (read (stage v z.2) f z.1) / wt z.2
  have hn : S.Nonempty := ⟨(0,0),by simp [S]⟩
  obtain ⟨⟨s,j⟩,he,hm⟩ := exists_max_image S w hn
  simp only [S,mem_product,mem_range,Nat.lt_succ_iff] at he
  have hj := wt_pos j
  refine ⟨w (s,j),div_nonneg (en_nn _) hj.le,?_,s,he.1,j,he.2,?_⟩
  · intro t ht m hm'
    rw [mul_comm,← div_le_iff₀ (wt_pos _)]
    exact hm (t,m) (by simpa [S,Nat.lt_succ_iff] using And.intro ht hm')
  · change _ = wt j * (_ / wt j)
    rw [mul_div_cancel₀ _ hj.ne']

/-- A finite sequence of absorption thresholds for decreasing slot counts. -/
def threshold (d : ℕ) : ℕ → ℝ
  | 0 => 1/2
  | n+1 => threshold d n ^ 2 / (2 * stepFee d)

theorem threshold_bounds (d n : ℕ) : 0 < threshold d n ∧ threshold d n ≤ 1/2 := by
  induction n with
  | zero => norm_num [threshold]
  | succ n ih =>
    rw [threshold]
    have hh : 0 < stepFee d := zero_lt_one.trans_le (stepFee_ge d)
    exact ⟨div_pos (sq_pos_of_pos ih.1) (by positivity),
      (div_le_iff₀ (by positivity : 0 < 2 * stepFee d)).mpr (by nlinarith [stepFee_ge d])⟩

theorem threshold_anti (d : ℕ) : Antitone (threshold d) := by
  apply antitone_nat_of_succ_le
  intro n
  have hg := threshold_bounds d n
  have hh : 0 < stepFee d := zero_lt_one.trans_le (stepFee_ge d)
  rw [threshold]
  apply (div_le_iff₀ (by positivity : 0 < 2 * stepFee d)).mpr
  nlinarith [mul_le_mul_of_nonneg_left (stepFee_ge d) hg.1.le]

theorem absorb_price (hs : ε ≤ threshold d (N+1) * X^2) :
    stepFee d * (ε+X*(threshold d (N+1)*X)) ≤ (threshold d N * X)^2 := by
  have hh : 0 < stepFee d := zero_lt_one.trans_le (stepFee_ge d)
  refine (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) hh.le).trans_eq ?_
  rw [threshold]
  field_simp
  ring

theorem absorb {ε : ℝ} (hX : 0 ≤ X) (hs : ε ≤ threshold d (d+1) * X^2)
    (h : ∀ s ≤ d, ∀ A : ℝ, 0 ≤ A → higher v f N s A → ∀ j ≤ N,
      en (read (stage v j) f s)^2 ≤ amp j * (stepFee d * (ε+X*A)))
    (s : ℕ) (hle : s ≤ d) :
    ∀ t, s ≤ t → t ≤ d → ∀ j ≤ N,
      en (read (stage v j) f t) ≤ wt j * (threshold d s * X) := by
  have grow (a : ℕ) (ha : a ≤ d) (ht : higher v f N a (threshold d (a+1)*X))
      (j : ℕ) (hj : j ≤ N) :
      en (read (stage v j) f a) ≤ wt j * (threshold d a*X) := by
    have he := hs.trans (mul_le_mul_of_nonneg_right
      (threshold_anti d (Nat.succ_le_succ ha)) (sq_nonneg _))
    apply (sq_le_sq₀ (en_nn _) (mul_nonneg (wt_pos _).le
      (mul_nonneg (threshold_bounds _ _).1.le hX))).mp
    rw [mul_pow]
    exact (h a ha _ (mul_nonneg (threshold_bounds _ _).1.le hX) ht j hj).trans
      (mul_le_mul_of_nonneg_left (absorb_price he) (amp_pos _).le)
  induction hle using Nat.decreasingInduction with
  | self =>
    intro t h₁ h₂
    obtain rfl := le_antisymm h₁ h₂
    apply grow _ le_rfl
    exact fun u hu hu' => (hu.not_ge hu').elim
  | of_succ s hsd ih =>
    intro t ht htd j hj
    rcases ht.eq_or_lt with rfl|hlt
    · exact grow _ htd (fun u hu => ih u hu) j hj
    exact (ih t hlt htd j hj).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (threshold_anti d (Nat.le_succ _)) hX) (wt_pos _).le)

end LogRank.Square
