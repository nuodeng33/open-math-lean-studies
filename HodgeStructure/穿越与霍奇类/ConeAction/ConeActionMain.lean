import ConeActionNonzero

namespace ConeAction

open MvPolynomial

variable {I J K L R V X : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    [Finite I] [Fintype J] [MeasurableSpace X] [CommRing R] [TopologicalSpace R]

theorem forced_deficit (A : I → ℝ) (out : J → V × V) (H : V → ℝ)
    (P : J → MvPolynomial I K)
    (h : ∀ y : I → L, ∃ j, aeval y (P j) ≠ 0) :
    ∃ D : ℝ, 0 < D ∧
    ∀ (v : AddValuation R (WithTop ℝ)) (f : K →+* R)
      (t γ : ℝ) (x : I → R) (b : V × V → ℝ) (S : J → Type*) (g : ∀ j, S j → R),
      (∀ a : ℝ, IsClosed {z | lower v a z}) →
      (∀ k, lower v 0 (f k)) → (∀ i, lower v (-(t * A i)) (x i)) →
      0 ≤ t → t ≤ 1 → 0 < γ →
      (∀ j, HasSum (g j) (-((eval₂Hom f x) (P j)))) →
      (∀ j i, Contribution H X v (out j) b t γ (g j i)) →
      γ / (D + γ) ≤ t := by
  obtain ⟨Q, hQ⟩ := bezout h
  obtain ⟨D, hD, hcover⟩ := bounded A (fun j => charge H (out j)) Q
  refine ⟨D, hD, ?_⟩
  intro v f t γ x b S g hc hf hb ht ht' hg hs hu
  exact threshold hD hg (obstruction hQ hcover hf hb ht ht' hg g hc hs hu)

omit [Finite I] [IsAlgClosed L] [Fintype J] [MeasurableSpace X] in
theorem above_series {v : AddValuation R (WithTop ℝ)} {a : ℝ}
    {S : Type*} {g : S → R} {e : R} (he : HasSum g e)
    (hc : IsClosed {w | ↑a < v w}) (hi : ∀ i, ↑a < v (g i)) : ↑a < v e := by
  apply hc.mem_of_tendsto he
  apply Filter.Eventually.of_forall
  intro s
  change ↑a < v (∑ i ∈ s, g i)
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi' ih =>
    rw [Finset.sum_insert hi']
    exact v.map_lt_add (hi i) ih

omit [Finite I] [IsAlgClosed L] [Fintype J] in
theorem single_limit {v : AddValuation R (WithTop ℝ)}
    {H : V → ℝ} {p : V × V} {n k : ℤ} {z : R}
    (test : ∀ q : ℕ, Nat.Prime q → (q : ℤ) ∣ n → (6 : ℕ) ≤ 2 * 1)
    (same : 2 ∣ k - n)
    (trivial : ∀ j : ℤ, j ≠ 0 → v (j : R) = 0)
    (lead : v z = ↑(charge H p))
    {S : Type*} (g : S → R) {e : R} (he : HasSum g e)
    (closed : IsClosed {w | ↑(charge H p) < v w})
    (u : S → List (Piece H X)) (w r : S → List (V × V)) (b : S → ℝ)
    (pair : ∀ i, paired (u i) p (w i) (r i))
    (quiet : ∀ i x, x ∈ w i → charge H x = 0)
    (extra : ∀ i, 0 < b i ∨ ∃ y ∈ u i, escapes y) (nn : ∀ i, 0 ≤ b i)
    (value : ∀ i, lower v (total (u i) + b i) (g i)) :
    (k : R) * z + e ≠ 0 := by
  have hk := parity_transfer (one_chord test) same
  have hu : ↑(charge H p) < v e := by
    apply above_series he closed
    intro i
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ?_) (value i)
    obtain ⟨hl,honly⟩ := isolated_output (pair i) (quiet i) (nn i)
    refine lt_of_le_of_ne hl fun hh => ?_
    obtain ⟨hb,hn⟩ := honly hh
    rcases extra i with h | ⟨y, hy, hyes⟩
    · exact h.ne' hb
    · exact hn y hy hyes
  intro eq
  have hx := neg_eq_iff_add_eq_zero.mpr eq
  rw [← hx, v.map_neg, v.map_mul, trivial k hk, zero_add, lead] at hu
  exact lt_irrefl _ hu

end ConeAction
