module

public import LogRank.RootTableCount

/-! If the remaining spectral cost is small, a real monochromatic-rectangle certificate follows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

theorem Realizes.finish [Nonempty X] (h : Realizes f u z T) (hT : T.Nonempty)
    (hsmall : value z T ≤ k) (hk : 0 < k) (hk' : k^2 + 1 ≤ u)
    (hc : 2 * Fintype.card Y ≤ 2^u * T.card) :
    ColumnCost.Two f u := by
  obtain ⟨Z,U,_,_,C,D,A,hr,ht,hd,ha,he⟩ := h
  let g := fun x y => Moment.test (A x) (z y)
  have hh := half hT (g := g) (fun _ _ => Angle.nn _)
    (by positivity : (0:ℝ) < (k:ℝ)^2)
    ((Moment.avg_mono fun y _ => ha (z y)).trans (mean_cap hsmall))
  let G := fun x => T.filter fun y => g x y ≤ 2*(k:ℝ)^2
  let K : Y → Matrix X Z ℝ := fun y => if y ∈ T then C else 0
  let B : Y → Matrix X U ℝ :=
    fun y => if y ∈ T then Matrix.of (fun x => A x *ᵥ z y) else 0
  refine ⟨Z,U,inferInstance,inferInstance,C,D,K,B,G,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i
    linarith only [ht i,hd i]
  · intro x y hy
    obtain ⟨hy,hg⟩ := mem_filter.mp hy
    simp only [B,K,ite_eq_left hy]
    change C x ⬝ᵥ C x + g x y ≤ _ ∧ 1 ≤ C x ⬝ᵥ C x
    have hku : (k:ℝ)^2 + 1 ≤ u := by exact_mod_cast hk'
    rw [ht]
    exact ⟨by linarith only [hg,hku],le_rfl⟩
  · intro y x i
    by_cases hy : y ∈ T
    · simp only [B,K,ite_eq_left hy]
      exact he y hy x i
    simp [B,K,hy]
  · apply le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    have h' := Nat.mul_le_mul_left (Fintype.card X) hc
    have h'' := Nat.mul_le_mul_left (2^u) hh
    change _ ≤ 2 * (2^u * ∑ x, ((T.filter fun y => g x y ≤ 2*(k:ℝ)^2).card))
    linarith only [h',h'']
  rw [← card_univ,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y _
  exact (min_le_left _ _).trans ((rank_mul_le_right _ _).trans ((rank_transpose _).le.trans hr))

end LogRank.RootTable
