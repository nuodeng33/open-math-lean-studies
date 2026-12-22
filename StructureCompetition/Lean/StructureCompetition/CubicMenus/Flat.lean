module

public import StructureCompetition.CubicMenus.Mass

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

variable {i j : ℕ}

lemma card_left (hj : j ≤ n) :
    (Finset.univ.filter (fun k : Fin n => k.val < j)).card = j := by
  rcases hj.eq_or_lt with rfl | h
  · simp
  · have he : Finset.univ.filter (fun k : Fin n => k.val < j) = Finset.Iio ⟨j,h⟩ := by
      ext k
      simp [Fin.lt_def]
    rw [he,Fin.card_Iio]

lemma card_right (hi : i ≤ n) :
    (Finset.univ.filter (fun k : Fin n => n-i ≤ k.val)).card = i := by
  have he : Finset.univ.filter (fun k : Fin n => n-i ≤ k.val) =
      (Finset.univ.filter (fun k : Fin n => k.val < n-i))ᶜ := by
    ext k
    simp
  rw [he,Finset.card_compl,card_left (Nat.sub_le _ _),Fintype.card_fin]
  omega

/-- Left and right plateaux, with an optional middle block of zeros. -/
noncomputable def flat (n i j : ℕ) (u v : ℝ) (k : Fin n) : ℝ :=
  if k.val < j then -v else if n-i ≤ k.val then u else 0

lemma flat_mono {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Monotone (flat n i j u v) := by
  intro k l h
  unfold flat
  split_ifs <;> first | omega | linarith

lemma flat_mass (hij : i+j ≤ n) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 < t) :
    ∑ k, |flat n i j u v k|^t = (i:ℝ)*u^t + (j:ℝ)*v^t := by
  have he (k : Fin n) : |flat n i j u v k|^t =
      (if n-i ≤ k.val then u^t else 0) + (if k.val < j then v^t else 0) := by
    unfold flat
    split_ifs <;> first | omega | simp [abs_of_nonneg hu, abs_of_nonneg hv,
      Real.zero_rpow ht.ne']
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, card_right (by omega),card_left (by omega),
    nsmul_eq_mul,nsmul_eq_mul]

lemma flat_outliers (hij : i+j ≤ n) {u v : ℝ} (hb : 0 ≤ b) (hu : b < u) (hv : b < v) :
    (hiSlots b (flat n i j u v)).card = i ∧ (loSlots b (flat n i j u v)).card = j := by
  have he : hiSlots b (flat n i j u v) = Finset.univ.filter (fun k : Fin n => n-i ≤ k.val) := by
    ext k
    simp only [mem_hiSlots,Finset.mem_filter,Finset.mem_univ,true_and,flat]
    split_ifs <;> constructor <;> intro h <;> first | omega | linarith
  have he' : loSlots b (flat n i j u v) = Finset.univ.filter (fun k : Fin n => k.val < j) := by
    ext k
    simp only [mem_loSlots,Finset.mem_filter,Finset.mem_univ,true_and,flat]
    split_ifs <;> constructor <;> intro h <;> first | omega | linarith
  rw [he,he',card_right (by omega),card_left (by omega)]
  exact ⟨rfl,rfl⟩

lemma flat_norm (𝕜 : Type*) [RCLike 𝕜] (hij : i+j ≤ n) (hpos : 0 < i+j) (ht : 0 < t) :
    let u := ((i+j:ℕ) : ℝ) ^ (-(1/t))
    schattenNorm t (HermitianMat.diag (𝕜 := 𝕜) (flat n i j u u)) = 1 := by
  intro u
  have h : 0 < ((i+j:ℕ) : ℝ) := by exact_mod_cast hpos
  have hu : 0 < u := Real.rpow_pos_of_pos h _
  have hpow : u^t = ((i+j:ℕ) : ℝ)⁻¹ := by
    unfold u
    rw [← Real.rpow_mul h.le,neg_mul,one_div_mul_cancel ht.ne',Real.rpow_neg_one]
  rw [schattenNorm,HermitianMat.sortedEig_diag (flat_mono hu.le hu.le),
    flat_mass hij hu.le hu.le ht,← add_mul,← Nat.cast_add,hpow,
    mul_inv_cancel₀ h.ne',Real.one_rpow]

theorem sphere_nonempty (𝕜 : Type*) [RCLike 𝕜] (hn : 0 < n) (ht : 0 < t) :
    {Y : HermitianMat 𝕜 n | schattenNorm t Y = 1}.Nonempty :=
  ⟨_,flat_norm 𝕜 (show n+0 ≤ n by omega) (by omega) ht⟩

/-- Every split of any positive number of permitted outliers is reached
on the sphere. For zero outliers use the next lemma when the cap is zero. -/
theorem realize_split (𝕜 : Type*) [RCLike 𝕜] (hb : 0 < b) (ht : 0 < t)
    (hij : i+j ≤ outlierCap n b t) (hpos : 0 < i+j) :
    let u := ((i+j:ℕ) : ℝ) ^ (-(1/t))
    let Y := HermitianMat.diag (𝕜 := 𝕜) (flat n i j u u)
    b < u ∧ schattenNorm t Y = 1 ∧
      (hiSlots b Y.sortedEig).card = i ∧ (loSlots b Y.sortedEig).card = j := by
  intro u Y
  obtain ⟨h,h'⟩ := (le_outlierCap_iff hb).mp hij
  have hu : b < u := (cap_eq_order_iff hb ht hpos).mp
    (le_antisymm (outlierCap_le _ _ _) ((le_outlierCap_iff hb).mpr ⟨le_rfl,h'⟩))
  refine ⟨hu,flat_norm 𝕜 h hpos ht,?_⟩
  unfold Y
  rw [HermitianMat.sortedEig_diag (flat_mono (hb.trans hu).le (hb.trans hu).le)]
  exact flat_outliers h hb.le hu hu

theorem realize_cap (𝕜 : Type*) [RCLike 𝕜] (hn : 0 < n) (hb : 0 < b) (ht : 0 < t)
    (hij : i+j = outlierCap n b t) :
    ∃ Y : HermitianMat 𝕜 n, schattenNorm t Y = 1 ∧
      (hiSlots b Y.sortedEig).card = i ∧ (loSlots b Y.sortedEig).card = j := by
  by_cases hpos : 0 < i+j
  · exact ⟨_,(realize_split 𝕜 hb ht hij.le hpos).2⟩
  · obtain ⟨Y,hY⟩ := sphere_nonempty 𝕜 hn ht
    have h := outliers_on_ball hb ht (le_of_eq (show schattenNorm t Y = 1 from hY))
    exact ⟨Y,hY,by omega,by omega⟩

end StructureCompetition.CubicMenus
