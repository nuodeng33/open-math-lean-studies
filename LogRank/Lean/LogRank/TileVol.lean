module

public import LogRank.TileVolBasis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite lattice counts in an arbitrary real inner product space.
Only the real span of the given family is used for volume. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.Tile

open Module Filter

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- A finite-radius counting bound. A dependent family gives zero Gram determinant. -/
theorem card_mul_gram_le (v : Fin n → E) (S : Finset E) {R : ℝ} (hR : 0 < R)
    (hv : ∑ i, ‖v i‖ ≤ R)
    (hS : ∀ x ∈ S, x ∈ Submodule.span ℤ (Set.range v) ∧ ‖x‖ ≤ R) :
    (S.card : ℝ) * Real.sqrt (Matrix.det (Matrix.of fun i j => inner ℝ (v i) (v j))) *
      (Real.sqrt n) ^ n ≤ (12 * R) ^ n := by
  by_cases hd : (Matrix.gram ℝ v).det = 0
  · change (S.card : ℝ) * Real.sqrt (Matrix.gram ℝ v).det * (Real.sqrt n) ^ n ≤ _
    rw [hd, Real.sqrt_zero, mul_zero, zero_mul]
    positivity
  have hi := Matrix.linearIndependent_of_det_gram_ne_zero hd
  let F := Submodule.span ℝ (Set.range v)
  let b : Basis (Fin n) ℝ F := Basis.span hi
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  have hbi (i : Fin n) : (b i : E) = v i := Basis.coe_span_apply hi i
  let e : F →ₗ[ℤ] E := F.subtype.restrictScalars ℤ
  have hmap : Submodule.map e (Submodule.span ℤ (Set.range b)) =
      Submodule.span ℤ (Set.range v) := by
    rw [Submodule.map_span, ← Set.range_comp, show e ∘ b = v from funext hbi]
  let f (x : S) : F := ⟨x, Submodule.span_le_restrictScalars ℤ ℝ (Set.range v)
    (hS x x.property).1⟩
  let g : S ↪ F := ⟨f, fun _ _ h => Subtype.ext (congrArg (fun z : F => (z : E)) h)⟩
  let T := S.attach.map g
  have ht : ∀ z ∈ T, z ∈ Submodule.span ℤ (Set.range b) ∧ ‖z‖ ≤ R := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz
    refine ⟨?_, (hS x x.property).2⟩
    have hx := (hS x x.property).1
    rw [← hmap] at hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
    have hy' : y = g x := Subtype.ext hyx
    exact hy' ▸ hy
  have hb : ∑ i, ‖b i‖ ≤ R := by
    apply le_trans _ hv
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖(b i : E)‖ = _
    rw [hbi]
  have hgram : (Matrix.of fun i j => inner ℝ (b i) (b j)) =
      Matrix.of fun i j => inner ℝ (v i) (v j) := by
    ext i j
    change inner ℝ (b i : E) (b j : E) = inner ℝ (v i) (v j)
    rw [hbi, hbi]
  have h := card_mul_basis_gram_le b T hR hb ht
  rwa [hgram, show T.card = S.card by simp [T]] at h

/-- At sufficiently large dyadic dilations the count is uniform over all finite subsets. -/
theorem eventually_card_mul_gram_le (L : Submodule ℤ E) (b : Basis (Fin n) ℤ L)
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ m : ℕ in atTop, ∀ S : Finset E,
      (∀ x ∈ S, x ∈ L ∧ ‖x‖ ≤ 2 ^ m * R) →
      (S.card : ℝ) * Real.sqrt (Matrix.det (Matrix.of fun i j => inner ℝ (b i : E) (b j : E))) *
        (Real.sqrt n) ^ n ≤ (2 ^ m * (64 * R)) ^ n := by
  let v : Fin n → E := L.subtype ∘ b
  have hspan : Submodule.span ℤ (Set.range v) = L := by
    unfold v
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have ht : Tendsto (fun m : ℕ => (2 : ℝ) ^ m * R) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hR
  filter_upwards [ht.eventually_ge_atTop (∑ i, ‖v i‖)] with m hm
  intro S hS
  apply (card_mul_gram_le v S (by positivity : 0 < (2 : ℝ) ^ m * R) hm
    (by rwa [hspan])).trans
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ = (2 : ℝ) ^ m * (12 * R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num) hR.le)
      (by positivity)

end LogRank.Tile

