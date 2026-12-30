import EichlerLabels

/-! One common quadratic reading and all proper repeated words still leave
a strict obstruction to a single additive transport of all labels. -/

namespace EichlerPlane
open Finset
noncomputable section

variable {I R M : Type*} [Fintype I] [CommRing R] [AddCommGroup M] [Module R M]
    {B : M →ₗ[R] M →ₗ[R] R} {Q : M → R} {v : I → M}

def insertZero (R : Type*) (M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    M →ₗ[R] Space R M where
  toFun := fun x => (x,0,0)
  map_add' := by intro a b; simp
  map_smul' := by intro t x; simp

def total (v : I → M) (a : I → R) (z t : R) :=
  (∑ i, a i • marks v t (some i)) + z • marks v t none

theorem total_eq (v : I → M) (a : I → R) (z t : R) :
    total v a z t = ((∑ i, a i • v i) - z • (∑ i, v i),z*t,0) := by
  have he : ∑ i, a i • marks v t (some i) = insertZero R M (∑ i, a i • v i) := by
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul]
    rfl
  unfold total
  rw [he]
  change ((∑ i, a i • v i), (0 : R), (0 : R)) + z • marks v t none = _
  simp [marks,sub_eq_add_neg]

theorem quadratic (Q : M → R) (v : I → M) (a : I → R) (z t : R) :
    form Q (total v a z t) = form Q (total v a z 0) := by simp [total_eq,form]

theorem signed_sum (v : I → M) (t : R) :
    (∑ i, marks v t (some i)) + marks v t none = (0,t,0) := by
  simpa [total] using total_eq v (fun _ => 1) 1 t

theorem no_global [Nontrivial R] (v : I → M) :
    ¬∃ T : Space R M →+ Space R M, ∀ i, T (marks v 0 i) = marks v 1 i := by
  rintro ⟨T,ht⟩
  have e := congrArg T (signed_sum v (0 : R))
  rw [map_add,map_sum] at e
  simp only [ht,signed_sum] at e
  change ((0,1,0) : Space R M) = T 0 at e
  rw [map_zero] at e
  exact one_ne_zero (congrArg (fun x : Space R M => x.2.1) e)

theorem contrast [DecidableEq I] [Nontrivial R] (h : Polar Q B) (hd : Dual B v) :
    (∀ a z t, form Q (total v a z t) = form Q (total v a z 0)) ∧
    (∀ (J : Type*) (word : J → Option I), (∃ o, ∀ j, word j ≠ o) →
      ∃ T : Space R M ≃ₗ[R] Space R M, (∀ x, form Q (T x) = form Q x) ∧
        ∀ j, T (marks v 0 (word j)) = marks v 1 (word j)) ∧
    ¬∃ T : Space R M →+ Space R M, ∀ i, T (marks v 0 i) = marks v 1 i :=
  ⟨quadratic Q v,fun _ word => any_word h hd word,no_global v⟩

end
end EichlerPlane
