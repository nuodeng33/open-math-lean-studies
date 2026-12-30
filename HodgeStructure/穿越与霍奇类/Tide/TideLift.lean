import TideWhole

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

theorem scaled_gap {p : ℕ} {x : Vec n} (hx : ∀ j, whole (lap x j))
    (hv : ∀ j, whole (weight p x j)) (j : ZMod n) :
    whole ((p:ℚ)^2*gap x j) := by
  have h := whole_sub (whole_sub (hv (j+1)) (hv j)) (whole_mul p (wave_gap hx j))
  have he : (p:ℚ)^2*gap x j = weight p x (j+1)-weight p x j - p*(wave x (j+1)-wave x j) := by
    simp only [weight,Pi.smul_apply,Pi.add_apply,smul_eq_mul,gap]
    ring
  rw [he]
  exact h

theorem one_integer {p : ℕ} {x : Vec n} (hp : 0 < p)
    (hn : 9*(p:ℚ)^2 ≤ (n:ℚ)) (hs : size x < 8)
    (hv : ∀ j, whole ((p:ℚ)^2*x j)) : ∃ j, whole (x j) := by
  by_contra! he
  have hm : ∀ j, 1 ≤ (p:ℚ)^2 * |x j| := by
    intro j
    have h0 : x j ≠ 0 := by
      intro h
      exact he j (h.symm ▸ whole_nul)
    have hu := whole_size (hv j) (mul_ne_zero (by positivity) h0)
    rwa [abs_mul,abs_of_nonneg (sq_nonneg (p:ℚ))] at hu
  have hh := sum_le_sum (s:=univ) (fun j _ => hm j)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,←mul_sum] at hh
  have hf := mul_lt_mul_of_pos_left hs (show 0 < (p:ℚ)^2 by positivity)
  unfold size at hf
  linarith [show 0 < (p:ℚ)^2 by positivity]

theorem lift_gaps {p : ℕ} {x : Vec n} (hp : 0 < p)
    (hn : 9*(p:ℚ)^2 ≤ (n:ℚ)) (hs : size x < 4)
    (hx : ∀ j, whole (lap x j)) (hv : ∀ j, whole (weight p x j)) :
    ∀ j, whole (gap x j) := by
  have hg : size (gap x) < 8 := by
    have h := size_sub (shift 1 x) x
    rw [size_turn] at h
    exact lt_of_le_of_lt h (by linarith)
  obtain ⟨i,hi⟩ := one_integer hp hn hg (scaled_gap hx hv)
  intro j
  have h := whole_add (even_gaps hx j i) hi
  rwa [sub_add_cancel] at h

theorem fill_line {x : Vec n} (hg : ∀ j, whole (gap x j)) (i j : ZMod n) :
    whole (x i-x j) := by
  have hi : ∀ k : ℕ, whole (x (j+k)-x j) := by
    intro k
    induction k with
    | zero => simpa using whole_nul
    | succ k ih =>
      have h := whole_add (hg (j+k)) ih
      rw [gap,sub_add_sub_cancel] at h
      rwa [Nat.cast_succ,←add_assoc]
  simpa [ZMod.natCast_zmod_val] using hi (i-j).val

theorem recover_whole {p : ℕ} {x : Vec n} (hp : 0 < p)
    (hn : 9*(p:ℚ)^2 ≤ (n:ℚ)) (hs : size x < 4)
    (hx : ∀ j, whole (lap x j)) (hv : ∀ j, whole (weight p x j)) :
    ∀ j, whole (x j) := by
  have hg := lift_gaps hp hn hs hx hv
  have hm : ∀ j, whole ((p:ℚ)^2*x j) := by
    intro j
    have hm : whole (wave x j) := fill_line hg (j+2) (j+ -2)
    rw [show (p:ℚ)^2*x j=weight p x j-p*wave x j by
      simp only [weight,Pi.smul_apply,Pi.add_apply,smul_eq_mul]; ring]
    exact whole_sub (hv j) (whole_mul p hm)
  obtain ⟨i,hi⟩ := one_integer hp hn (by linarith : size x < 8) hm
  intro j
  have h := whole_add (fill_line hg j i) hi
  rwa [sub_add_cancel] at h

end
end ShortLevel
