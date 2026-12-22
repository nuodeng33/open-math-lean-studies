module

public import StructureCompetition.TranslatedMatrices.Entry

/-! The last nonzero mixed row survives the limit after a single power rescaling. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {A : Mat n} {W : Space n} {i j : Fin n} {p q : ℝ → Vec n}

def leadingValue (A : Mat n) (W : Space n) (i j : Fin n) :=
  cutoff (pivots W) i * cutoff (factors W (i.val+j.val) j) j * block A W i j

lemma leading_ne (h : block A W i j ≠ 0) : leadingValue A W i j ≠ 0 := by
  obtain ⟨hi,hj⟩ := outside_both (h := i.val+j.val) h
  exact mul_ne_zero (mul_ne_zero hi hj) h

lemma last_entry (A : Mat n) (W : Space n) (i j a b : Fin n) :
    (if a.val+b.val = i.val+j.val then
      cutoff (pivots W) a * cutoff (factors W (i.val+j.val) j) b * block A W a b else 0) =
    if a = i then if b = j then leadingValue A W i j else 0 else 0 := by
  by_cases he : a = i ∧ b = j
  · rcases he with ⟨rfl,rfl⟩
    simp [leadingValue]
  have h0 : (if a = i then if b = j then leadingValue A W i j else 0 else 0) = 0 := by
    split_ifs <;> tauto
  rw [h0]
  split
  next hh => rw [isolate W i j a b hh he,mul_zero,zero_mul]
  rfl

theorem last_limit (hp : Tendsto p atTop (𝓝 (cutoff (pivots W))))
    (hq : Tendsto q atTop (𝓝 (cutoff (factors W (i.val+j.val) j))))
    (hm : ∀ a b : Fin n, i.val+j.val < a.val+b.val → block A W a b = 0) :
    Tendsto (fun t => ∑ a, ∑ b, entry A W p q (i.val+j.val) a b t) atTop
      (𝓝 (leadingValue A W i j)) := by
  let L := fun (a b : Fin n) =>
    if a = i then if b = j then leadingValue A W i j else 0 else 0
  have he (a b : Fin n) :
      Tendsto (entry A W p q (i.val+j.val) a b) atTop (𝓝 (L a b)) := by
    have hh := entry_limit hp hq (hm a b)
    rw [last_entry] at hh
    exact hh
  have hh (a : Fin n) := tendsto_finsetSum (f := entry A W p q (i.val+j.val) a)
    (a := L a) Finset.univ (fun b _ => he a b)
  have h := tendsto_finsetSum (f := fun a t => ∑ b, entry A W p q (i.val+j.val) a b t)
    (a := fun a => ∑ b, L a b) Finset.univ (fun a _ => hh a)
  have hs : ∑ a, ∑ b, L a b = leadingValue A W i j := by
    rw [Finset.sum_eq_single i]
    · simp [L]
    · intro a _ ha; simp [L,ha]
    simp
  rwa [hs] at h

end

end StructureCompetition.TranslatedMatrices
