import OneLoss

/-!
# What all eligible substitutions at one point can detect

This part involves one family D at a time.  The squarefree linear
combination is arbitrary.  It need not be a monomial.
-/
set_option autoImplicit false

namespace MixedTest

open scoped Classical

variable {K B ι : Type} [Field K] [CommRing B] [Algebra K B] [Fintype ι]

/-- Read one squarefree linear combination, using eligible assignments into B. -/
noncomputable def readout (a : Finset ι → K) (x : ι → B) : B :=
  ∑ S : Finset ι, a S • ∏ i ∈ S, x i

theorem one_test_kernel {D : Set (Finset ι)} (hd : Down D)
    (a : Finset ι → K) (B : Type) [CommRing B] [Algebra K B] :
    (∀ x : ι → B, Fits D x → readout a x = 0) ↔
      ∀ S ∈ D, Reaches B S.card → a S = 0 := by
  constructor
  · intro h S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hs hr
      obtain ⟨x, hx, nz, outside⟩ := restricted_witness hd hs hr
      have e := h x hx
      unfold readout at e
      rw [Finset.sum_eq_single_of_mem S (Finset.mem_univ _)] at e
      · exact (smul_eq_zero.mp e).resolve_right nz
      · intro T _ hne
        by_cases hsub : T ⊆ S
        · by_cases ht : (∏ i ∈ T, x i) = 0
          · rw [ht, smul_zero]
          · have ha := ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
              (hd hsub hs) (reached_by T hx.1 ht)
            rw [ha, zero_smul]
        · obtain ⟨i, hi, ho⟩ := Finset.not_subset.mp hsub
          rw [Finset.prod_eq_zero hi (outside i ho), smul_zero]
  · intro h x hx
    apply Finset.sum_eq_zero
    intro S _
    by_cases hv : (∏ i ∈ S, x i) = 0
    · rw [hv, smul_zero]
    · have hs : S ∈ D := by
        by_contra no
        exact hv (hx.2 S no)
      rw [h S hs (reached_by S hx.1 hv), zero_smul]

def Hidden (D : Set (Finset ι)) (d : ℕ) (a : Finset ι → K) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra K A] [Module.Finite K A],
    SplitLocal K A → Module.finrank K A ≤ d →
    ∀ x : ι → A, Fits D x → readout a x = 0

theorem length_kernel {D : Set (Finset ι)} (hd : Down D)
    (a : Finset ι → K) (d : ℕ) :
    Hidden D d a ↔ ∀ S ∈ D, 2 ^ S.card ≤ d → a S = 0 := by
  constructor
  · intro h S hs hsize
    obtain ⟨A, cr, alg, fin, dim, loc, u, sq, nz⟩ := (local_exact K S.card).1
    have visible : Reaches A S.card := ⟨u, sq, nz⟩
    exact (one_test_kernel hd a A).mp (h A loc (dim.trans_le hsize)) S hs visible
  · intro h A _ _ _ _ hdim
    apply (one_test_kernel hd a A).mpr
    rintro S hs ⟨u, sq, nz⟩
    exact h S hs ((nonzero_product_lower u sq nz).trans hdim)

end MixedTest
