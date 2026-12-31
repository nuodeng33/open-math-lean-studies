import PunctureProjection

namespace Puncture
variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]

/-- Push the j-th column against the parameter power a-1-k. Only
parameters of degree a-1 and a survive. -/
def piece (a k j : ℕ) (h : R) (x : G) : G :=
  (if a - 1 - k + j = a - 1 then x else 0) +
  (if a - 1 - k + j = a then h • x else 0)

theorem incidence_row (h : R) (γ : ℕ → G) {a k : ℕ} (hk : k < a)
    (top : γ a = 0) :
    ∑ i ∈ Finset.range a, piece a k i h (γ i) = γ k + h • γ (k+1) := by
  have e : ∀ i, a - 1 - k + i = a - 1 ↔ i = k := by intro i; omega
  have f : ∀ i, a - 1 - k + i = a ↔ i = k + 1 := by intro i; omega
  simp only [piece, e, f, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_range,ite_eq_left hk]
  by_cases u : k + 1 < a
  · rw [ite_eq_left u]
  · have t : k + 1 = a := by omega
    rw [ite_eq_right u,t,top,smul_zero]

/-- All powers and all slices start from a single table of coefficients. -/
def corrected (a : ℕ) (h : R) (γ : ℕ → G) (k : ℕ) : G :=
  (-h)^k • ∑ i ∈ Finset.range a, piece a k i h (γ i)

theorem corrected_eq (h : R) (γ : ℕ → G) {a k : ℕ} (hk : k < a)
    (top : γ a = 0) : corrected a h γ k = measured h γ k := by
  rw [corrected,incidence_row h γ hk top,measured]

theorem all_rows (h : R) (γ : ℕ → G) (a : ℕ) (top : γ a = 0) :
    ∑ k ∈ Finset.range a, corrected a h γ k = γ 0 := by
  refine Eq.trans ?_ (constants h γ a top)
  exact Finset.sum_congr rfl fun k hk => corrected_eq h γ (Finset.mem_range.mp hk) top

theorem descended (a b : ℕ) (family : ℕ → AddSubgroup G)
    (mono : ∀ i j, i ≤ j → family i ≤ family j)
    (h : R) (γ : ℕ → G) (top : γ a = 0)
    (slices : ∀ k < a, ∃ w r, w ≤ a + b ∧ r ≤ w - (a-1-k) ∧
                corrected a h γ k ∈ family (r - k)) :
    γ 0 ∈ family (b+1) := by
  apply support_bound _ h γ a top
  intro k hk
  obtain ⟨w,r,hw,hr,hs⟩ := slices k hk
  rw [← corrected_eq h γ hk top]
  exact mono _ _ (slice_dimension b a k w hk hw r hr) hs

end Puncture
