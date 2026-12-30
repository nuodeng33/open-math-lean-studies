module

public import LogRank.TileDualGram
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! An independent integral dual list has a complementary integral
list orthogonal to it. Their volumes are compared without any index loss. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k m : ℕ}
open Module

theorem abs_int_pos {d : ℤ} (hd : (d : ℝ) ≠ 0) : 1 ≤ |(d:ℝ)| := by
  have hz : d ≠ 0 := by exact_mod_cast hd
  have h : (1:ℤ) ≤ |d| := by
    by_cases hp : 0 ≤ d
    · rw [abs_of_nonneg hp]; omega
    rw [abs_of_neg (by omega : d < 0)]
    omega
  exact_mod_cast h

private theorem volume_of_identity {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {d : ℤ} (h : ((d:ℝ) * c^2)^2 = a^2 * c^2 * b^2) : c ≤ a*b := by
  have he : (d:ℝ) ≠ 0 := by
    intro hz
    rw [hz,zero_mul,zero_pow (by decide : 2 ≠ 0)] at h
    exact (by positivity : 0 < a^2 * c^2 * b^2).ne h
  have ht : (|(d:ℝ)| * c)^2 = (a*b)^2 := by
    rw [mul_pow,sq_abs]
    apply mul_right_cancel₀ (by positivity : c^2 ≠ 0)
    calc
      _ = ((d:ℝ) * c^2)^2 := by ring
      _ = _ := h
      _ = _ := by ring
  have hh : |(d:ℝ)| * c ≤ a*b :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp ht.le
  exact (le_mul_of_one_le_left hc.le (abs_int_pos he)).trans hh

variable [FiniteDimensional ℝ E]

theorem dual_complement (b : Basis (Fin n) ℝ E)
    (w : Fin k → E) (hw : ∀ i j, ∃ z : ℤ, inner ℝ (w i) (b j) = z)
    (hi : LinearIndependent ℝ w) :
    ∃ u : Fin (n-k) → E, (∀ i, u i ∈ Submodule.span ℤ (Set.range b)) ∧
      LinearIndependent ℝ u ∧ (∀ i j, inner ℝ (w i) (u j) = 0) ∧
      mass u ≤ mass w * mass b := by
  have hk : k ≤ n := by
    have h := hi.fintype_card_le_finrank
    rwa [finrank_eq_card_basis b,Fintype.card_fin,Fintype.card_fin] at h
  obtain ⟨A,hA⟩ := integral_coordinates b w hw
  obtain ⟨c,g,hg⟩ := kernel_tail (b.restrictScalars ℤ) A hk
  let x := fun i => (c i : E)
  have hm : mass x = mass b := mass_int_basis b c
  have hx : LinearIndependent ℝ x := independent_of_mass_pos
    (hm.symm ▸ mass_pos b.linearIndependent)
  let B := basisOfLinearIndependentOfCardEqFinrank' x hx (finrank_eq_card_basis b).symm
  let C := B.reindex g.symm
  have hC (i) : C i = x (g i) := by
    simp [C,B,Basis.reindex_apply,coe_basisOfLinearIndependentOfCardEqFinrank']
  let u := fun i => x (g (.inr i))
  have hu : LinearIndependent ℝ u := hx.comp (fun i => g (.inr i))
    (fun _ _ h => Sum.inr.inj (g.injective h))
  have ho (i j) : inner ℝ (w i) (u j) = 0 := by
    change inner ℝ (w i) (c (g (.inr j)) : E) = 0
    rw [hA,hg]
    simp
  refine ⟨u, fun i => (c (g (.inr i))).property, hu, ho, ?_⟩
  have hv (i j) : ∃ z : ℤ, inner ℝ (w i) (C (.inl j)) = z := by
    rw [hC]
    exact ⟨_,hA (c (g (.inl j))) i⟩
  obtain ⟨d,hd⟩ := block_det C w u (fun i => hC _) ho hv
  have hdC : (gram ℝ C).det = (gram ℝ x).det := by
    rw [show (C : _ → E) = x ∘ g from funext hC]
    exact det_submatrix_equiv_self g (gram ℝ x)
  rw [hdC,← mass_sq,← mass_sq,← mass_sq,hm] at hd
  exact volume_of_identity (mass_pos hi) (mass_pos b.linearIndependent) (mass_pos hu) hd

end LogRank.Tile
