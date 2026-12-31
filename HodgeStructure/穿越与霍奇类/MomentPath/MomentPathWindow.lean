import MomentPathDegree

noncomputable section
open Matrix
namespace MomentPath
variable {n q : ℕ}

variable {P : Type*} [Fintype P] [DecidableEq P] (label : Fin n → P)
    {d : Fin n → ℝ} {w c : P → ℝ}

theorem increasing {k : ℕ} {b : ℝ} (hk : k ≠ 0) (hb : 0 < b) :
    StrictMono (fun m : ℕ => b * (m:ℝ)^k) := by
  intro x y h
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (Nat.cast_lt.mpr h) (Nat.cast_nonneg x) hk) hb

theorem finite_window (hw : ∀ p, 0 < w p) (hc : ∀ p, 0 ≤ c p) (hd : ∀ i, 0 < d i)
    (hi : Function.Injective d) {k : ℕ} {b : ℝ} (hk : k ≠ 0) (hb : 0 < b)
    (start : ℕ) : ∃ m : ℕ, start ≤ m ∧ m ≤ start + n*(n-1)/2 ∧
       saturated n (quantities label d w c (b * (m:ℝ)^k)) := by
  classical
  let s := Finset.Icc start (start+n*(n-1)/2)
  let f (m : ℕ) := b * (m:ℝ)^k
  have ha : n*(n-1)/2 < (s.image f).card := by
    rw [Finset.card_image_of_injective s (increasing hk hb).injective]
    unfold s
    rw [Nat.card_Icc]
    omega
  obtain ⟨t,ht,hu⟩ := hit (constantBlocks label c) hi (s.image f) ha
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ht
  have hlow := Finset.mem_Icc.mp hm
  have ht' : 0 ≤ f m := mul_nonneg hb.le (pow_nonneg (Nat.cast_nonneg m) k)
  have he := metric_pos label hw
  have hg := weighted_pos label hw hc hd ht'
  refine ⟨m,hlow.1,hlow.2,exact_rank he hg hu,?_,fun _ hq k => all_small he hg hu k hq⟩
  intro q l
  change (hankel (mu (line d (constantBlocks label c) (f m)) _ _) q l).PosSemidef
  rw [gram he hg,← conjTranspose_eq_transpose_of_trivial]
  exact (pos_power he hg l).posSemidef.conjTranspose_mul_mul_same _

end MomentPath
