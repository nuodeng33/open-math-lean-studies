module

public import LogRank.TileMass

/-! Lower bounds for a cover on polynomial supports. For exponent at
least two the rank-one bound has no loss depending on the degree. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
  {d a s k : ℕ}

omit [Fintype X] in
theorem rank_le_features (f : X → Y → Bool) (d : ℕ) (hd : 0 < d) :
    (bitMatrix f).rank ≤ (features f d).rank := by
  let j : Fin d := ⟨0,hd⟩
  let w (y : Y) (i : Fin d) := if i = j then some y else none
  have h : (features f d).submatrix id w = bitMatrix f := by
    ext x y
    rw [Matrix.submatrix_apply, features_apply,
      Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [w]
    · intro i _ hi
      simp [w,hi]
  exact h ▸ (features f d).rank_submatrix_le id w

theorem Stable.patch_product (h : Stable f d a) (ha : 0 < a) (hp : Patch f d s k) :
    stableRank f ^ a *
      ((features f d).rank * (features (Function.swap f) d).rank) ^ (a-1) ≤ k * 2 ^ (s+1) := by
  obtain ⟨U,V,hu,hv,ht⟩ := hp
  let _ := h.left
  let _ := h.right
  have he := h.exposed_area ha hu hv
  have hm := h.tile_sum ht
  let N := Fintype.card X * Fintype.card Y
  let G := (features f d).rank * (features (Function.swap f) d).rank
  have hn : 0 < N := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ ≤ U.card * V.card * G * (stableRank f ^ a * G^(a-1)) :=
      Nat.mul_le_mul_right _ he
    _ = U.card * V.card * stableCost f d ^ a := by
      change _ = _ * (stableRank f * G)^a
      rw [mul_pow (stableRank f) G a]
      conv_rhs => rw [show G ^ a = G ^ (a-1) * G by
        rw [← pow_succ, Nat.sub_add_cancel ha]]
      ring
    _ ≤ k * (N * 2 ^ (s+1)) := hm
    _ = _ := by ring

theorem Stable.patch_power (h : Stable f d a) (ha : 0 < a) (hd : 0 < d)
    (hp : Patch f d s k) :
    (bitMatrix f).rank ^ a * ((bitMatrix f).rank ^ 2) ^ (a-1) ≤ k * 2 ^ (s+1) := by
  apply le_trans _ (h.patch_product ha hp)
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_right _ _) _)
  apply Nat.pow_le_pow_left
  rw [sq]
  exact Nat.mul_le_mul (rank_le_features _ _ hd)
    ((swap_rank f).symm.trans_le (rank_le_features _ _ hd))

theorem Stable.patch_no_loss (h : Stable f d a) (ha : 2 ≤ a)
    (hr : 2 ≤ (bitMatrix f).rank) (hp : Patch f d 1 k) : (bitMatrix f).rank ^ a ≤ k := by
  by_cases hd : d = 0
  · subst d
    let _ := h.left
    let _ := h.right
    simpa [stableRank, max_eq_right (show 1 ≤ (bitMatrix f).rank by omega),
      features_zero_rank] using h.patch_bound (by omega) hp
  have hh := h.patch_power (by omega) (Nat.pos_of_ne_zero hd) hp
  have hb : 2 ^ (1+1 : ℕ) ≤ ((bitMatrix f).rank ^ 2) ^ (a-1) := by
    apply (Nat.pow_le_pow_left hr 2).trans
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (show 0 < (bitMatrix f).rank ^ 2 by positivity)
        (show 1 ≤ a-1 by omega))
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hb).trans hh) (by decide)

theorem Stable.all_degree_obstruction (h : Stable f d a) (ha : 2 ≤ a)
    (hr : 2 ≤ (bitMatrix f).rank) (hk : k < 2^a) : ¬ Patch f d 1 k :=
  fun hp => hk.not_ge ((Nat.pow_le_pow_left hr a).trans (h.patch_no_loss ha hr hp))

end LogRank
