import FolioNecessary
namespace Folio
open Finset
variable {I : Type*} [DecidableEq I]

omit [DecidableEq I] in
theorem w_prod (U : Finset I) (p : I → ℚ) (h : ∀ i ∈ U, Whole (p i)) :
    Whole (∏ i ∈ U, p i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using w_one
  | @insert i U hi ih =>
    rw [prod_insert hi]
    exact w_mul (h i (mem_insert_self _ _)) (ih (fun j hj => h _ (mem_insert_of_mem hj)))

def bundle (J : Finset I) (p r : I → ℚ) (U : Finset I) :=
  (∏ i ∈ U, p i)*(∏ i ∈ J \ U, r i)

theorem bundle_split (J U V : Finset I) (h : U ⊆ J) (g : V ⊆ U) :
    J \ (U \ V) = V ∪ (J \ U) := by
  ext i
  simp only [mem_sdiff,mem_union]
  have a : i ∈ U → i ∈ J := fun iU => h iU
  have c : i ∈ V → i ∈ U := fun iV => g iV
  by_cases iU : i ∈ U <;> by_cases iV : i ∈ V <;> simp_all

theorem bundle_twist (J : Finset I) (p r b : I → ℚ) {U : Finset I} (h : U ⊆ J) :
    twist b (bundle J p r) U = bundle J (fun j => b j*r j+p j) r U := by
  unfold twist bundle
  rw [prod_add, sum_mul]
  apply sum_congr rfl
  intro V hv
  have g := mem_powerset.mp hv
  have e : Disjoint V (J \ U) :=
    disjoint_left.mpr (fun _ he ht => (mem_sdiff.mp ht).2 (g he))
  rw [bundle_split J U V h g,prod_union e,prod_mul_distrib]
  ring

theorem bundle_valid (J : Finset I) (p r b : I → ℚ)
    (hr : ∀ j, Whole (r j)) (hp : ∀ j, Whole (b j*r j+p j)) :
    valid J b (bundle J p r) := by
  intro U h
  rw [bundle_twist J p r b h]
  exact w_mul (w_prod _ _ (fun j _ => hp j)) (w_prod _ _ (fun j _ => hr j))

end Folio
