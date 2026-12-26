module

public import RA18.SparseMinimum

/-! Complete implication from failure of the original isometry statement
to a finite minimum obstruction with contact constraints. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset

/-- A necessary and sufficient counterexample format. It does not assert
that an extremal obstruction exists. -/
theorem failure_iff_contacts :
    ¬ Original ↔ ∃ (r n : ℕ) (A : Frame n r) (w : Fin n → ℝ),
      Extremal A w ∧ n ≤ (contacts A w).card ∧
      (∀ i, r ≤ (contactsAt A w i).card) ∧
      ∀ (i : Fin n) (h : Fin r → ℝ), h ≠ 0 →
        ∃ T : Finset (Fin n), Effective A w T i ∧
          ∀ x : Fin r → ℝ, x ≠ 0 → gap A w T x = 0 → h ⬝ᵥ x ≠ 0 := by
  constructor
  · intro hf
    obtain ⟨r,n,A,w,he⟩ := minimum_exists hf
    refine ⟨r,n,A,w,he,?_,contact_count he.minimum,fun i _ hh => contact_spans he.minimum i hh⟩
    simpa only [Fintype.card_fin] using total_contacts he.minimum he.posRank
  rintro ⟨_,_,_,_,he,_⟩
  exact he.failure

end RA18.Weight
