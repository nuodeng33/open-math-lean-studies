import KSFinalSnRecipes

namespace KSFinal
namespace SpinNorm

def unitAt (i : Slot) : Bag := fun k => if k = i then 1 else 0
def diff (i j : Slot) : Bag := unitAt i - unitAt j
def duo (i j : Slot) : Bag := unitAt i + unitAt j
def comp (i j : Slot) : Bag := fun k => duo i j k - 1

@[simp] theorem unit_total (i : Slot) : total (unitAt i) = 1 := by
  simp [total, unitAt]

@[simp] theorem duo_total (i j : Slot) : total (duo i j) = 2 := by
  simp [total, duo, Finset.sum_add_distrib, unitAt]

@[simp] theorem diff_total (i j : Slot) : total (diff i j) = 0 := by
  simp [diff]

@[simp] theorem duo_mass (i j : Slot) : mass (duo i j) = 2 := by
  have nn (k : Slot) : 0 ≤ duo i j k := by
    simp only [duo, Pi.add_apply, unitAt]
    split_ifs <;> simp_all
  calc
    mass (duo i j) = total (duo i j) :=
      Finset.sum_congr rfl fun k _ => abs_of_nonneg (nn k)
    _ = 2 := duo_total i j

theorem diff_mass {i j : Slot} (h : i ≠ j) : mass (diff i j) = 2 := by
  calc
    mass (diff i j) = total (duo i j) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      simp only [duo, diff, Pi.add_apply, Pi.sub_apply, unitAt]
      split_ifs <;> simp_all
    _ = 2 := duo_total i j

theorem comp_tied (i j : Slot) : Tied 1 (comp i j) (duo i j) :=
  ⟨fun _ => rfl, by simp⟩

theorem comp_mass {i j : Slot} (h : i ≠ j) : mass (comp i j) = 2 := by
  have np (k : Slot) : comp i j k ≤ 0 := by
    simp only [comp, duo, Pi.add_apply, unitAt]
    split_ifs <;> simp_all
  calc
    mass (comp i j) = total (-comp i j) :=
      Finset.sum_congr rfl fun k _ => abs_of_nonpos (np k)
    _ = 2 := by rw [total_neg, total_of_tied (comp_tied i j)]; norm_num

theorem comp_self (i : Slot) : mass (comp i i) = 4 := by
  calc
    mass (comp i i) = ∑ _ : Slot, (1:ℤ) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      simp only [comp, duo, Pi.add_apply, unitAt]
      split <;> norm_num
    _ = 4 := by simp [Slot]

theorem tile_diff {i j : Slot} (h : i ≠ j) : Tile (diff i j) (diff i j) :=
  ⟨diff_mass h, diff_mass h, 0, by simp [Tied]⟩

theorem tile_duo {i j : Slot} (h : i ≠ j) : Tile (comp i j) (duo i j) :=
  ⟨comp_mass h, duo_mass i j, 1, comp_tied i j⟩

theorem fit_diff {x : Bag} {i j : Slot} (hi : 0 < x i) (hj : x j < 0) :
    Fits (diff i j) x := by
  have h : i ≠ j := by intro e; rw [e] at hi; omega
  intro k
  by_cases u : k = i
  · subst k
    norm_num [diff, unitAt, h, abs_of_pos hi, abs_of_nonneg (show 0 ≤ x i - 1 by omega)]
  by_cases v : k = j
  · subst k
    norm_num [diff, unitAt, u, abs_of_neg hj, abs_of_nonpos (show x j + 1 ≤ 0 by omega)]
  simp [diff, unitAt, u, v]

theorem fit_duo {d : ℤ} {x y : Bag} {i j : Slot} (h : Tied d x y) (n : i ≠ j)
    (hi : 0 < y i) (hj : 0 < y j) (lo : ∀ k, k ≠ i → k ≠ j → y k < d) :
    Fits (comp i j) x ∧ Fits (duo i j) y := by
  constructor <;> intro k
  · by_cases u : k = i
    · subst k; simp [comp, duo, unitAt, n]
    by_cases v : k = j
    · subst k; simp [comp, duo, unitAt, u]
    have hk : x k < 0 := by rw [h.1 k]; exact sub_neg.mpr (lo k u v)
    norm_num [comp, duo, unitAt, u, v, abs_of_neg hk,
      abs_of_nonpos (show x k + 1 ≤ 0 by omega)]
  · by_cases u : k = i
    · subst k
      norm_num [duo, unitAt, n, abs_of_pos hi, abs_of_nonneg (show 0 ≤ y i - 1 by omega)]
    by_cases v : k = j
    · subst k
      norm_num [duo, unitAt, u, abs_of_pos hj, abs_of_nonneg (show 0 ≤ y j - 1 by omega)]
    simp [duo, unitAt, u, v]

end SpinNorm
end KSFinal
