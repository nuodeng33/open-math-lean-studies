module

public import StructureCompetition.CubicMenus.Prefixes

@[expose] public section

namespace StructureCompetition.CubicMenus

variable {n p : ℕ} {x : Fin n → ℝ} {b t : ℝ}

/-- Tail energy in terms of decreasing masses (largest first). -/
noncomputable def tailEnergy (b t : ℝ) (p : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n with p ≤ i.val, excessMass b t (x i)

theorem tailEnergy_le_prefix_average (hb : 0 ≤ b) (ht : 1 ≤ t)
    (hx : Antitone x) (h0 : ∀ i, 0 ≤ x i) (hs : 0 < ∑ i, x i) (p : ℕ) :
    tailEnergy b t p x ≤
      ∑ k, prefixWeight x k * tailEnergy b t p (prefixPoint (∑ i, x i) k) := by
  unfold tailEnergy
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_le_sum ?_
  intro i _
  have hp (k : Fin n) : 0 ≤ prefixPoint (∑ i, x i) k i := by
    unfold prefixPoint
    split
    · exact div_nonneg hs.le (by positivity)
    · exact le_rfl
  have h := excessMass_jensen Finset.univ hb ht _ _ (weight_nonneg hx h0) hp (weight_sum hs)
  rw [prefix_reconstruct hs] at h
  exact h

theorem tailEnergy_prefix (hb : 0 ≤ b) (ht : 0 < t) (s : ℝ) (p : ℕ) (k : Fin n) :
    tailEnergy b t p (prefixPoint s k) =
      ((k.val+1-p:ℕ):ℝ)*excessMass b t (s / ((k.val:ℝ)+1)) := by
  let J := Finset.univ.filter (fun i : Fin n => p ≤ i.val)
  have he : J.filter (fun i => i ≤ k) =
      (Finset.Iic k) \ (Finset.univ.filter (fun i => i.val < p ∧ i ≤ k)) := by
    ext i
    simp [J]
    omega
  have hc : (J.filter (fun i => i ≤ k)).card = k.val+1-p := by
    by_cases h : p ≤ k.val
    · rw [he,Finset.card_sdiff_of_subset (by
        intro i hi; exact Finset.mem_Iic.mpr (Finset.mem_filter.mp hi).2.2),Fin.card_Iic]
      have hu : Finset.univ.filter (fun i : Fin n => i.val < p ∧ i ≤ k) =
          Finset.Iio ⟨p,h.trans_lt k.isLt⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
        omega
      rw [hu,Fin.card_Iio]
    · have hzero : J.filter (fun i => i ≤ k) = ∅ := by
        ext i
        simp [J]
        omega
      rw [hzero,Finset.card_empty]
      omega
  have hterm (i : Fin n) : excessMass b t (prefixPoint s k i) =
      if i ≤ k then excessMass b t (s / ((k.val:ℝ)+1)) else 0 := by
    unfold prefixPoint
    split
    · rfl
    · exact excessMass_zero hb ht
  change (∑ i ∈ J, _) = _
  simp_rw [hterm]
  rw [← Finset.sum_filter,Finset.sum_const,hc,nsmul_eq_mul]

/-- A drop witnessing at least the original tail cost. Its last
coordinate was positive, so flattening never creates new positions. -/
theorem flatten_tail (hb : 0 ≤ b) (ht : 1 ≤ t) (hx : Antitone x)
    (h0 : ∀ i, 0 ≤ x i) (hs : 0 < ∑ i, x i) (p : ℕ) :
    ∃ k : Fin n, 0 < x k ∧
      tailEnergy b t p x ≤ ((k.val+1-p:ℕ):ℝ)*excessMass b t ((∑ i, x i) / ((k.val:ℝ)+1)) := by
  let c := tailEnergy b t p x
  let g := fun k : Fin n => tailEnergy b t p (prefixPoint (∑ i, x i) k)
  have wpos : ∀ k, 0 ≤ prefixWeight x k := weight_nonneg hx h0
  have hsum : ∑ k, prefixWeight x k * c = c := by rw [← Finset.sum_mul,weight_sum hs,one_mul]
  have hupper := tailEnergy_le_prefix_average hb ht hx h0 hs p
  have hex : ∃ k, 0 < prefixWeight x k ∧ c ≤ g k := by
    by_contra! h
    have hl (k) (hk : 0 < prefixWeight x k) :
        prefixWeight x k * g k < prefixWeight x k * c :=
      mul_lt_mul_of_pos_left (h k hk) hk
    obtain ⟨k,hk,hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (weight_sum hs |>.trans_ne one_ne_zero)
    have hlt : (∑ i, prefixWeight x i * g i) < ∑ i, prefixWeight x i * c := by
      refine Finset.sum_lt_sum ?_ ⟨k,hk,hl k (lt_of_le_of_ne (wpos k) (Ne.symm hk'))⟩
      intro i _
      rcases (wpos i).eq_or_lt with hi|hi
      · rw [← hi,zero_mul,zero_mul]
      · exact (hl i hi).le
    exact (hlt.trans_eq hsum).not_ge hupper
  obtain ⟨k,hk,hc⟩ := hex
  have hd : 0 < stepDrop x k := by
    by_contra! h
    rw [prefixWeight,le_antisymm h (drop_nonneg hx h0 k),mul_zero,zero_div] at hk
    exact lt_irrefl _ hk
  exact ⟨k,positive_of_drop h0 hd,hc.trans_eq (tailEnergy_prefix hb (by linarith) _ _ _)⟩

end StructureCompetition.CubicMenus
