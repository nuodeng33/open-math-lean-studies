import ParityGradient
/-! Two applications to the real, simultaneous logistic step. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset

attribute [local irreducible] positive negative positives negatives live

private theorem mirror_active {u : Hidden} (h : u.2.2 < u.2.1) (i : Site)
    (hi : i ∈ positives u) (hp : 0 < p i + 0) :
    ∃ j ∈ negatives u, swapped 0 i j := by
  obtain ⟨hgi,hpc⟩ := (memP (i := i)).mp hi
  obtain ⟨j,hj⟩ := swap_exists i (d := 0) (encoded i).2.2.1 hp (encoded i).1
  refine ⟨j, (memN (i := j)).mpr ⟨?_,?_⟩,hj⟩
  · have hg := mul_pos (sub_pos.mpr h) (sub_pos.mpr (Nat.cast_lt.mpr hpc : (p i:ℝ) < c i))
    simp only [g,gate,x,hj.1,hj.2,Nat.add_zero] at hgi ⊢
    linarith
  · rw [hj.1,hj.2]
    exact hpc

private theorem shifted_active {u : Hidden}
    (hu : 0 < u.2.1) (hv : u.2.2 ≤ u.2.1) (i : Site) (hi : i ∈ positives u)
    (ht : c i < L) : ∃ j ∈ negatives u, swapped 1 i j := by
  obtain ⟨hgi,hpc⟩ := (memP (i := i)).mp hi
  obtain ⟨j,hj⟩ := swap_exists i (d := 1) ht (by omega) (by omega)
  refine ⟨j,(memN (i := j)).mpr ⟨?_,?_⟩,hj⟩
  · have he : (p i:ℝ) + 1 ≤ c i := by exact_mod_cast hpc
    have hg := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr he)
    simp only [g,gate,x,hj.1,hj.2,Nat.cast_add,Nat.cast_one] at hgi ⊢
    linarith
  · rw [hj.1,hj.2]; omega

theorem downward_slope {S : State} (ha : 0 < (S 0).1)
    (hp : (S 0).2.2.1 < 0) (hc : (S 0).2.2.2 < (S 0).2.2.1)
    (hz : (S 0).2.1 + 414 * (S 0).2.2.2 < 0)
    (hn : (negatives (S 0).2).Nonempty) :
    slope S < 0 := by
  have hs (i : Site) (hi : i ∈ positives (S 0).2) : c i < 414 := by
    obtain ⟨hgi,_⟩ := (memP (i := i)).mp hi
    by_contra! hh
    have hpp := mul_nonpos_of_nonpos_of_nonneg hp.le (Nat.cast_nonneg (α := ℝ) (p i))
    have hcc := mul_le_mul_of_nonpos_left
      (show (414:ℝ) ≤ c i by exact_mod_cast hh) (hc.trans hp).le
    simp only [g,gate,x] at hgi
    linarith
  exact slope_negative ha 0 (fun i hi => (hs i hi).trans (by decide))
    (fun i hi _ => hs i hi) (mirror_active hc) hn

theorem origin_slope {S : State} (ha : 0 < (S 0).1)
    (hl : (live L (S 0).2).Nonempty)
    (hd : 0 < (S 0).2.2.1 - (S 0).2.2.2)
    (hu : |(S 0).2.1| ≤ (S 0).2.2.1 - (S 0).2.2.2)
    (hw : gate (S 0).2 (probe L) ≤ 0) :
    slope S < 0 := by
  rw [input.2.2.2.2] at hw
  simp only [gate,mul_zero,add_zero] at hw
  let u := (S 0).2
  have hu' := abs_le.mp hu
  obtain ⟨i,hi⟩ := hl
  have hgi := (mem_live (i := i) (u := (S 0).2)).mp hi
  have hp : 0 < u.2.1 := by
    by_contra! h
    have he := mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg (α := ℝ) (p i))
    have hc : 1 ≤ (c i:ℝ) := by exact_mod_cast (encoded i).2.1
    have hcc := mul_le_mul_of_nonpos_left hc (show u.2.2 ≤ 0 by change 0 < u.2.1 - u.2.2 at hd; linarith)
    simp only [g,gate,x] at hgi
    change -(u.2.1-u.2.2) ≤ u.1 ∧ u.1 ≤ u.2.1-u.2.2 at hu'
    change u.1 + u.2.1 * 414 ≤ 0 at hw
    change 0 < u.1 + u.2.1 * ↑(p i) + u.2.2 * ↑(c i) at hgi
    linarith
  have ht (j : Site) (hj : j ∈ positives u) : c j < L := by
    obtain ⟨hgj,hpc⟩ := (memP (i:=j)).mp hj
    have hc := (encoded j).2.2.1
    by_contra! hn
    have he := hc.antisymm hn
    have hpp := mul_le_mul_of_nonneg_left
      (show (p j:ℝ) ≤ 827 by exact_mod_cast (encoded j).1) hp.le
    simp only [g,gate,x,he] at hgj
    rw [show (L:ℝ)=827 by norm_num [L]] at hgj
    change -(u.2.1-u.2.2) ≤ u.1 ∧ u.1 ≤ u.2.1-u.2.2 at hu'
    change u.1 + u.2.1 * 414 ≤ 0 at hw
    change 0 < u.1 + u.2.1 * ↑(p i) + u.2.2 * ↑(c i) at hgi
    linarith
  have hs := fun j hj => shifted_active hp (show u.2.2 ≤ u.2.1 from (sub_pos.mp hd).le) j hj (ht j hj)
  apply slope_negative ha 1 ht (fun j _ h => by omega) (fun j hj _ => hs j hj)
  rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h|h
  · obtain ⟨j,hj,_⟩ := hs i ((memP (i:=i)).mpr ⟨hgi,h⟩)
    exact ⟨j,hj⟩
  · exact ⟨i,(memN (i:=i)).mpr ⟨hgi,h⟩⟩

end MAIS.CoinLine.Parity
