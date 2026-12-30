import FolioColumn
namespace Folio
open Finset
variable {I L : Type*} [DecidableEq I] [DecidableEq L]

def slots (J : Finset I) (f : I → L) (a : L) := J.filter (fun i => f i = a)

omit [DecidableEq I] in
theorem slots_le (J : Finset I) (f : I → L) (a : L) :
    slots J f a ⊆ J := filter_subset _ _

theorem table_row (J : Finset I) (f : I → L) (b : L → I → ℚ) (a : L) :
    step J (b a) (slots J f a) =
      ∏ j ∈ J, factor (fun i => b i j) (f j) a := by
  let p := fun j => factor (fun i => b i j) (f j) a
  have e := prod_sdiff (f:=p) (slots_le J f a)
  have h1 : weight (b a) (J \ slots J f a) = ∏ j ∈ J \ slots J f a, p j := by
    apply prod_congr rfl
    intro j hj
    obtain ⟨g,h⟩ := mem_sdiff.mp hj
    have t : f j ≠ a := fun m => h (mem_filter.mpr ⟨g,m⟩)
    exact (ite_eq_right t).symm
  have h2 : (weight (b a) (slots J f a))⁻¹ = ∏ j ∈ slots J f a, p j := by
    unfold weight
    rw [←prod_inv_distrib]
    apply prod_congr rfl
    intro j hj
    exact (ite_eq_left (mem_filter.mp hj).2).symm
  rw [step,h1,h2]
  exact e

def price (R : Finset L) (J : Finset I) (f : I → L) (b : L → I → ℚ) :=
  ∏ a ∈ R, step J (b a) (slots J f a)

theorem price_ne (R : Finset L) (J : Finset I) (f : I → L) (b : L → I → ℚ) :
    price R J f b ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => step_ne _ _ _

theorem column_law (R : Finset L) (J : Finset I) (f : I → L)
    (b : L → I → ℚ) (ad : ∀ j ∈ J, f j ∈ R)
    (ok : ∀ j ∈ J, Whole (∑ a ∈ R, b a j)) : Whole (price R J f b) := by
  simp only [price, table_row J f b]
  rw [prod_comm]
  exact w_prod _ _ (fun j hj => column (ad _ hj) (b:=fun i => b i j) (ok j hj))

end Folio
