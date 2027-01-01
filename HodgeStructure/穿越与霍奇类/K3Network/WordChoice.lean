import WordPrice

namespace KSPrice
variable {b k : ℕ} {I : Type}

def pay (L : I → ℤ) (w : Fin k → I) := ∑ j, L (w j)

def picked (a : Fin b → I) (hb : 0 < b) (j : Fin k) : I :=
  a ⟨j.val%b, Nat.mod_lt _ hb⟩

def block (i : Fin b) (u : Fin (k/b)) : Fin k := by
  have h := Nat.mul_le_mul_right b u.isLt
  have hh := Nat.div_mul_le_self k b
  rw [Nat.succ_mul] at h
  exact ⟨u.val*b+i.val, by omega⟩

theorem injBlock (i : Fin b) : Function.Injective (block (k:=k) i) := by
  intro u v e
  have h := congrArg Fin.val e
  change u.val*b + i.val = v.val*b + i.val at h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h))

theorem blockPick (a : Fin b → I) (hb : 0 < b) (i : Fin b) (u : Fin (k/b)) :
    picked (k:=k) a hb (block i u) = a i := by
  apply congrArg a
  apply Fin.ext
  change (u.val*b+i.val)%b=i.val
  rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]

theorem worst (hb : 0 < b) (q : ℤ) (L : Fin b → I → ℤ) (a : Fin b → I)
    (h : ∀ i, q ≤ L i (a i)) (h0 : ∀ i j, 0 ≤ L i (a j)) :
    ∃ w : Fin k → I, ∀ i, (k/b : ℕ) * q ≤ pay (L i) w := by
  refine ⟨picked a hb, ?_⟩
  intro i
  calc
    _ = ∑ _u : Fin (k/b), q := by simp
    _ ≤ ∑ u : Fin (k/b), L i (picked (k:=k) a hb (block i u)) := by
      apply Finset.sum_le_sum
      intro u _
      rw [blockPick]
      exact h i
    _ = ∑ j ∈ Finset.univ.image (block (k:=k) i), L i (picked a hb j) := by
      rw [Finset.sum_image (injBlock i).injOn]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _j _ _ => h0 i _)

theorem best [DecidableEq I] (hb : 0 < b) (q : ℤ) (hq : 0 ≤ q) (t : Fin b ↪ I)
    (L : Fin b → I → ℤ) (h : ∀ i a, L i a ≤ if a = t i then q else 0) (w : Fin k → I) :
    ∃ i, pay (L i) w ≤ (k/b : ℕ) * q := by
  obtain ⟨i,hi⟩ := rare hb w t
  refine ⟨i, ?_⟩
  calc
    _ ≤ ∑ j : Fin k, if w j = t i then q else 0 := Finset.sum_le_sum (fun j _ => h i (w j))
    _ = (count (t i) w:ℤ) * q := by
      unfold count
      rw [Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp
    _ ≤ _ := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hi) hq

theorem cost [DecidableEq I] (hb : 0 < b) (q : ℤ) (hq : 0 ≤ q) (t : Fin b ↪ I)
    (L : Fin b → I → ℤ) (h : ∀ i a, L i a ≤ if a = t i then q else 0)
    (h0 : ∀ i j, 0 ≤ L i (t j)) (h1 : ∀ i, q ≤ L i (t i)) (d : ℤ) :
    (∀ w : Fin k → I, ∃ i, pay (L i) w ≤ d) ↔ (k/b : ℕ) * q ≤ d := by
  constructor
  · intro hd
    obtain ⟨w,hw⟩ := worst (k:=k) hb q L t h1 h0
    obtain ⟨i,hi⟩ := hd w
    exact (hw i).trans hi
  · intro hd w
    obtain ⟨i,hi⟩ := best hb q hq t L h w
    exact ⟨i,hi.trans hd⟩

end KSPrice