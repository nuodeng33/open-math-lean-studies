import RealDecoder

/-! Positive power sums as exact moments of anchored diagonal Gram systems. -/

open Matrix Finset
open scoped Classical
noncomputable section
namespace BoundaryGram

private def padAtom {s : ℕ} (f : Fin s → ℝ) (i : Fin (s+1)) : ℝ :=
  if h : i.val < s then f ⟨i.val, h⟩ else 0

private theorem padAtom_nonneg {s : ℕ} (f : Fin s → ℝ) (hf : ∀ i, 0 < f i)
    (i : Fin (s+1)) : 0 ≤ padAtom f i := by
  unfold padAtom
  split
  · exact (hf _).le
  · exact le_rfl

private theorem padAtom_cast {s : ℕ} (f : Fin s → ℝ) (i : Fin s) :
    padAtom f i.castSucc = f i := by
  simp [padAtom, i.isLt]

/-- The distinct Gram entries are exactly the given frequencies, even when
some of the frequencies coincide. The last point is a common zero anchor. -/
theorem positive_realization_exact {s : ℕ} (a w : Fin s → ℝ)
    (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 < w i) :
    ∃ z : Fin (s+1) → Fin (s+1) → ℝ, ∃ c : Fin (s+1) → ℝ,
      (∃ x, z x = 0) ∧ entries z = univ.image a ∧
      ∀ k : ℕ, moment z c 0 k = ∑ i, w i * (a i)^(k+1) := by
  let z : Fin (s+1) → Fin (s+1) → ℝ := fun i => Pi.single i (Real.sqrt (padAtom a i))
  let c : Fin (s+1) → ℝ := fun i => Real.sqrt (padAtom w i)
  have diag (i : Fin (s+1)) : z i ⬝ᵥ z i = padAtom a i := by
    dsimp only [z]
    rw [single_dotProduct, Pi.single_eq_same, ← sq, Real.sq_sqrt (padAtom_nonneg a ha i)]
  have off (i j : Fin (s+1)) (h : i ≠ j) : z i ⬝ᵥ z j = 0 := by
    dsimp only [z]
    rw [single_dotProduct, Pi.single_eq_of_ne h, mul_zero]
  refine ⟨z, c, ⟨Fin.last s, ?_⟩, ?_, ?_⟩
  · simp [z, padAtom]
  · ext v
    constructor
    · intro hv
      obtain ⟨hne, hm⟩ := mem_erase.mp hv
      obtain ⟨⟨i, j⟩, _, he⟩ := mem_image.mp hm
      change z i ⬝ᵥ z j = v at he
      have hij : i = j := by
        by_contra h
        exact hne (he.symm.trans (off i j h))
      subst j
      rw [diag, padAtom] at he
      split at he
      · rename_i h
        exact mem_image.mpr ⟨⟨i.val, h⟩, mem_univ _, he⟩
      · exact (hne he.symm).elim
    intro hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    refine mem_erase.mpr ⟨(ha i).ne',
      mem_image.mpr ⟨(i.castSucc, i.castSucc), mem_univ _, ?_⟩⟩
    exact (diag i.castSucc).trans (padAtom_cast a i)
  intro k
  have row (i : Fin (s+1)) :
      (∑ j, c i * c j * reading k (z i) (z j) 0) = padAtom w i * (padAtom a i)^(k+1) := by
    rw [Fintype.sum_eq_single i]
    · rw [reading_eq, zero_add, diag]
      dsimp only [c]
      rw [← sq, Real.sq_sqrt (padAtom_nonneg w hw i)]
    intro j h
    rw [reading_eq, off i j h.symm, zero_add, zero_pow (Nat.succ_ne_zero _), mul_zero]
  unfold moment
  simp_rw [row]
  rw [Fin.sum_univ_castSucc]
  simp only [padAtom_cast]
  simp [padAtom]

/-- Realize a positive power sum for every order simultaneously. -/
theorem positive_realization {s : ℕ} (a w : Fin s → ℝ) (ha : ∀ i, 0 < a i)
    (hw : ∀ i, 0 < w i) :
    ∃ z : Fin (s+1) → Fin (s+1) → ℝ, ∃ c : Fin (s+1) → ℝ,
      (∃ x, z x = 0) ∧ (entries z).card ≤ s ∧
      ∀ k : ℕ, moment z c 0 k = ∑ i, w i * (a i)^(k+1) := by
  obtain ⟨z, c, hx, hentries, hm⟩ := positive_realization_exact a w ha hw
  refine ⟨z, c, hx, ?_, hm⟩
  rw [hentries]
  exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])

end BoundaryGram
end
