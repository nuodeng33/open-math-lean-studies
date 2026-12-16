import ParityBalance

/-! The other price-increasing orientation. Charge each off-top position
    to the price with the same encoded index in the top row. Skipping the
    diagonal costs at most one price coefficient; three sites suffice. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset

private def netHeight (u : Hidden) (j : Fin L) :=
  max (u.1 + u.2.1 * j.val + u.2.2 * (L : ℝ)) 0

private theorem top_strong {u : Hidden} (hp : 0 < u.2.1) (hc : 0 ≤ u.2.2)
    (hx : 0 ≤ gate u (probe L)) :
    827 * u.2.1 < ∑ j : Fin L, netHeight u j := by
  rw [input.2.2.2.2] at hx
  simp only [gate,mul_zero,add_zero] at hx
  let i : Fin L := ⟨824,by decide⟩
  let j : Fin L := ⟨825,by decide⟩
  let k : Fin L := ⟨826,by decide⟩
  have hs : (∑ a ∈ ({i,j,k} : Finset (Fin L)), netHeight u a) ≤ ∑ a, netHeight u a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _
  apply lt_of_lt_of_le _ hs
  have hi : i ∉ ({j,k} : Finset (Fin L)) := by simp [i, j, k, Fin.ext_iff]
  have hj : j ∉ ({k} : Finset (Fin L)) := by simp [j, k, Fin.ext_iff]
  rw [sum_insert hi,sum_insert hj,sum_singleton]
  have h (a : Fin L) : ((a.val:ℝ)-414) * u.2.1 ≤ netHeight u a := by
    apply le_trans _ (le_max_left _ _)
    nlinarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) L)]
  have hi' := h i
  have hj' := h j
  have hk' := h k
  norm_num [i,j,k] at hi' hj' hk' ⊢
  linarith

private def val (u : Hidden) (i : Datum L) :=
  weight eps i * label i * max (g u i) 0
private def m := eps / (L:ℝ)^2
private def t : Fin L := ⟨0,by decide⟩
private theorem mpos : 0 < m := by norm_num [m,eps,L]

private theorem top_lower {u : Hidden} (j : Fin L) :
    1654 * m * netHeight u j ≤ val u (t,j) := by
  have hc : c (L:=L) (t,j) = L := (encoded (t,j)).2.2.2.2.mp rfl
  have hp : p (t,j) = j.val := by rw [p, hc, if_pos j.isLt]
  have hw : 1654 * m ≤ weight eps (t,j) := by norm_num [m,eps,L,weight,t]
  unfold val g gate x label
  simp only [hc,hp,if_pos j.isLt,mul_one]
  exact mul_le_mul_of_nonneg_right hw (le_max_right _ _)

private theorem off_lower {u : Hidden} (hp : 0 < u.2.1) (hc : 0 ≤ u.2.2)
    (k j : Fin L) (hk : k ≠ t) :
    -m * (netHeight u j + u.2.1) ≤ val u (k,j) := by
  have hpp : p (k,j) ≤ j.val+1 := by unfold p; split <;> simp
  have hcc : c (k,j) ≤ L := (encoded (k,j)).2.2.1
  have hm : -m ≤ weight eps (k,j) * label (k,j) := by
    have h0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
    have hwm : weight eps (k,j) = m := by simp [weight,h0,m]
    rw [hwm,label]
    split <;> linarith [mpos]
  have hg : max (g u (k,j)) 0 ≤ netHeight u j + u.2.1 := by
    unfold netHeight
    refine max_le ?_ (add_nonneg (le_max_right _ _) hp.le)
    apply le_trans _ (add_le_add_right (le_max_left _ _) _)
    have a := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hpp : (p (k,j):ℝ) ≤ ↑(j.val+1)) hp.le
    have b := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcc : (c (k,j):ℝ) ≤ ↑L) hc
    push_cast at a
    unfold g gate x
    dsimp only
    linarith
  exact (mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr mpos.le)).trans
    (mul_le_mul_of_nonneg_right hm (le_max_right _ _))

private theorem sumComp {A : Type} [Fintype A] [DecidableEq A] (t : A)
    (v : A → ℝ) (a b : ℝ) (ha : a ≤ v t) (hb : b ≤ 0)
    (hh : ∀ k, k ≠ t → b ≤ v k) :
    Fintype.card A * b + a ≤ ∑ k, v k := by
  calc
    _ = ∑ k, (b + if k = t then a else 0) := by simp [sum_add_distrib]
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      by_cases h : k = t
      · subst k; simp only [if_true]; exact (add_le_of_nonpos_left hb).trans ha
      · rw [if_neg h, add_zero]; exact hh k h

theorem no_upward_balance {u : Hidden} (hp : 0 < u.2.1) (hc : 0 ≤ u.2.2)
    (hx : 0 ≤ gate u (probe L)) : ¬ balanced u := by
  let S := ∑ j, netHeight u j
  have hs : 827 * u.2.1 < S := top_strong hp hc hx
  have ht : 1654 * m * S ≤ ∑ j, val u (t,j) := by
    unfold S; rw [mul_sum]; exact sum_le_sum fun j _ => top_lower j
  have ho (k : Fin L) (hk : k ≠ t) : -m * (S+827*u.2.1) ≤ ∑ j, val u (k,j) := by
    have he : S + 827*u.2.1 = ∑ j, (netHeight u j + u.2.1) := by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      change S + 827*u.2.1 = S + (827:ℕ) * u.2.1
      norm_num
    rw [he,mul_sum]
    exact sum_le_sum fun j _ => off_lower hp hc k j hk
  have hn := sumComp t (fun k => ∑ j, val u (k,j)) _ _ ht
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr mpos.le) (by linarith)) ho
  rw [Fintype.card_fin] at hn
  have hl : (L:ℝ) = 827 := by norm_num [L]
  rw [hl] at hn
  intro h
  change (∑ i, val u i) = 0 at h
  rw [Fintype.sum_prod_type] at h
  change (∑ k, ∑ j, val u (k,j)) = 0 at h
  rw [h] at hn
  linarith [mul_pos mpos (sub_pos.mpr hs)]

theorem positive_price_tied_endpoint {u : Hidden} (hp : 0 < u.2.1)
    (hx : gate u (probe L) = 0) (ht : ∃ i : Datum L, g u i = 0) (h : balanced u) :
    ∀ i : Datum L, g u i ≤ 0 := by
  rcases lt_or_ge u.2.2 0 with hc|hc
  · exact no_mixed_probe_tie hp hc hx ht h
  · exact (no_upward_balance hp hc hx.ge h).elim
end MAIS.CoinLine.Parity
