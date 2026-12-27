module

public import LogRank.StableSupport

/-! On a normalized table every cover by low-rank tiles must pay
for the area of its two exposed sets. The inequalities are exact
integer comparisons and place no size assumption on the tiles. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {d a s k : ℕ} {U : Finset X} {V : Finset Y}

theorem Stable.tiles (h : Stable f d a) (ht : Tiles f U V s k) :
    U.card * V.card * stableRank f^a ≤
      k * (Fintype.card X * Fintype.card Y * (max 1 s)^a) := by
  classical
  obtain ⟨I,inst,hI,L,R,hcov,hr⟩ := ht
  let C i := L i ×ˢ R i
  have hc : U ×ˢ V ⊆ Finset.univ.biUnion C := by
    intro p hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    obtain ⟨i,hx,hy⟩ := hcov _ hx _ hy
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_product.mpr ⟨hx,hy⟩⟩
  have h₁ := (Finset.card_le_card hc).trans Finset.card_biUnion_le
  rw [Finset.card_product] at h₁
  apply (Nat.mul_le_mul_right _ h₁).trans
  rw [Finset.sum_mul]
  have h₂ (i : I) : (C i).card * stableRank f^a ≤
      Fintype.card X * Fintype.card Y * (max 1 s)^a := by
    unfold C
    rw [Finset.card_product]
    exact (h.rank (L i) (R i)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le_max_left _ (hr i)) _))
  apply (Finset.sum_le_sum (fun i _ => h₂ i)).trans
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hI

theorem Stable.exposed_area (h : Stable f d a) (ha : 0 < a)
    (hu : Exposes (features f d) Finset.univ U)
    (hv : Exposes (features (Function.swap f) d) Finset.univ V) :
    Fintype.card X * Fintype.card Y ≤
      U.card * V.card * ((features f d).rank * (features (Function.swap f) d).rank) := by
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul (h.exposed ha hu) (h.exposed_swap ha hv)

private theorem combine_density {n m w t u k : ℕ} (hn : 0 < n)
    (he : n ≤ m*u) (ht : m*w ≤ k*(n*t)) : w ≤ k*t*u := by
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n*w ≤ (m*u)*w := Nat.mul_le_mul_right _ he
    _ = m*w*u := Nat.mul_right_comm _ _ _
    _ ≤ k*(n*t)*u := Nat.mul_le_mul_right _ ht
    _ = n*(k*t*u) := by ring

/-- The product of both feature ranks pays for the support
restriction. No support fraction occurs in the final comparison. -/
theorem Stable.patch_bound (h : Stable f d a) (ha : 0 < a) (hp : Patch f d s k) :
    stableRank f^a ≤ k * (max 1 s)^a *
      ((features f d).rank * (features (Function.swap f) d).rank) := by
  obtain ⟨U,V,hu,hv,ht⟩ := hp
  let _ := h.left
  let _ := h.right
  exact combine_density (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
    (h.exposed_area ha hu hv) (h.tiles ht)

theorem Stable.patch_rank (h : Stable f d a) (ha : 0 < a) (hp : Patch f d s k) :
    (bitMatrix f).rank^a ≤ k * (max 1 s)^a * ((bitMatrix f).rank+1)^(2*d) := by
  have h₂ := features_rank (Function.swap f) d
  rw [swap_rank f] at h₂
  rw [two_mul,pow_add]
  apply (Nat.pow_le_pow_left (le_max_right 1 (bitMatrix f).rank) a).trans
  exact (h.patch_bound ha hp).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (features_rank f d) h₂))

theorem Stable.patch_half (h : Stable f d a) (ha : 0 < a) (hp : Patch f d s k)
    (hr : 2 * max 1 s ≤ (bitMatrix f).rank) :
    2^a ≤ k * ((bitMatrix f).rank+1)^(2*d) := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 s)) a)
  rw [← mul_pow,Nat.mul_right_comm k]
  exact (Nat.pow_le_pow_left hr a).trans (h.patch_rank ha hp)

/-- At rank at least two, a rank-one patch on a stable table
requires at least rank^(a-4d) tiles when a ≥ 4d. -/
theorem Stable.patch_one_lower (h : Stable f d a) (ha : 0 < a) (hp : Patch f d 1 k)
    (hr : 2 ≤ (bitMatrix f).rank) (hd : 4*d ≤ a) :
    (bitMatrix f).rank^(a-4*d) ≤ k := by
  let r := (bitMatrix f).rank
  have hr' : 2 ≤ r := hr
  have hsq : r+1 ≤ r^2 := by nlinarith
  have hw : r^a ≤ k * (r+1)^(2*d) := by simpa [r] using h.patch_rank ha hp
  have he : (r+1)^(2*d) ≤ r^(4*d) := by
    rw [show 4*d = 2*(2*d) by omega,pow_mul r]
    exact Nat.pow_le_pow_left hsq _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < r) (4*d))
  change r^(a-4*d) * r^(4*d) ≤ _
  rw [← pow_add,Nat.sub_add_cancel hd]
  exact hw.trans (Nat.mul_le_mul_left _ he)

/-- A sufficiently high normalization exponent forces an actual
rank-at-most-one table if a rank-one patch is supplied. -/
theorem Stable.rank_le_one_of_patch (h : Stable f d a)
    (ha : 4*d < a) (hk : k < 2^(a-4*d)) (hp : Patch f d 1 k) :
    (bitMatrix f).rank ≤ 1 := by
  by_contra! hr
  exact hk.not_ge ((Nat.pow_le_pow_left hr _).trans
    (h.patch_one_lower (by omega) hp hr ha.le))

/-- A conditional density reduction. Only the selected stable block
needs a patch. The hypothesis is explicit and is not assumed globally. -/
theorem rank_one_block_of_stable_patches [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (ha : 4*d < a) (hk : k < 2^(a-4*d))
    (hp : ∀ (S : Finset X) (T : Finset Y), Stable (block f S T) d a →
      Patch (block f S T) d 1 k) :
    ∃ (S : Finset X) (T : Finset Y), S.Nonempty ∧ T.Nonempty ∧
      (bitMatrix (block f S T)).rank ≤ 1 ∧
      Fintype.card X * Fintype.card Y ≤
        S.card * T.card * ((bitMatrix f).rank+1)^(a*(2*d+1)) := by
  obtain ⟨S,T,hs,ht,h,he⟩ := stable_block f d a
  exact ⟨S,T,hs,ht,h.rank_le_one_of_patch ha hk (hp S T h),he⟩

end LogRank
