import VolumeWreathMotion

/-! Append at most one earlier terminal block at each height to pair
all occurrences strictly below the designated height. -/
noncomputable section
namespace VolumeWreath.Palette

variable (p : Palette)

def copiesAt (s : Finset ℕ) (x : p.A) : ℕ := ∑ j ∈ s, total j p (atom x)

theorem untouched {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range n) (x : p.A)
    (hx : p.a + n ≤ p.grade x) : p.copiesAt s x = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have h : j < n := Finset.mem_range.mp (hs hj)
  apply strict
  omega

theorem descend (n : ℕ) (f : p.A → ℕ)
    (hf : ∀ x y, p.grade x = p.grade y → f x = f y) :
    ∃ s ⊆ Finset.range n, ∀ x, p.grade x < p.a + n →
        (f x + p.copiesAt s x) % 2 = 0 := by
  induction n generalizing f with
  | zero =>
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    intro x hx
    have h := p.floor x
    omega
  | succ n ih =>
    by_cases h : ∃ x, p.grade x = p.a + n ∧ f x % 2 ≠ 0
    · obtain ⟨y,hy,hy'⟩ := h
      obtain ⟨s,hs,hv⟩ := ih (fun x => f x + total n p (atom x)) (by
        intro x z e
        rw [hf x z e, constant_on_grade n e])
      have hns : n ∉ s := fun hn => Nat.lt_irrefl _ (Finset.mem_range.mp (hs hn))
      refine ⟨insert n s, ?_, ?_⟩
      · rw [Finset.range_add_one]
        exact Finset.insert_subset_insert n hs
      intro x hx
      have hins : p.copiesAt (insert n s) x =
          total n p (atom x) + p.copiesAt s x := Finset.sum_insert hns
      rw [hins, ← Nat.add_assoc]
      by_cases hlt : p.grade x < p.a + n
      · exact hv x hlt
      have he : p.grade x = p.a+n := by omega
      rw [once x he, hf x y (he.trans hy.symm), p.untouched hs x he.ge]
      omega
    · obtain ⟨s,hs,hv⟩ := ih f hf
      refine ⟨s, Finset.Subset.trans hs (Finset.range_mono (Nat.le_succ n)), ?_⟩
      intro x hx
      by_cases hlt : p.grade x < p.a + n
      · exact hv x hlt
      have he : p.grade x = p.a+n := by omega
      rw [p.untouched hs x he.ge, Nat.add_zero]
      exact Classical.byContradiction fun hn => h ⟨x,he,hn⟩

theorem pair_lower (n : ℕ) :
    ∃ s ⊆ Finset.range n, ∀ x : p.A,
      (p.grade x < p.a + n → (total n p (atom x) + p.copiesAt s x) % 2 = 0) ∧
      (p.grade x = p.a + n → total n p (atom x) + p.copiesAt s x = 1) ∧
      (p.a + n < p.grade x → total n p (atom x) + p.copiesAt s x = 0) := by
  obtain ⟨s, hs, hv⟩ := p.descend n (fun x => total n p (atom x)) (by
    intro x y e
    exact constant_on_grade n e)
  refine ⟨s,hs,fun x => ⟨hv x,?_,?_⟩⟩
  · intro h
    rw [once x h, p.untouched hs x h.ge]
  · intro h
    rw [strict x h, p.untouched hs x h.le]

end VolumeWreath.Palette
