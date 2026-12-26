module

public import CutRanks.Symmetric

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open Module Submodule

variable {K : Type} [Field K] {V U E S : Space K} {n k l r c : ℕ}
  {x : Fin n → K[X]}

/-- Polynomial coefficients in this independence test may have any degree
through r. This is strictly stronger than scalar linear independence. -/
def Independent (r : ℕ) (x : Fin n → K[X]) : Prop :=
  ∀ u : Fin n → K[X], (∀ i, (u i).natDegree ≤ r) →
    ∑ i, x i * u i = 0 → ∀ i, u i = 0

def combine (x : Fin n → K[X]) (S : Space K) : (Fin n → S) →ₗ[K] K[X] where
  toFun u := ∑ i, x i * (u i : K[X])
  map_add' u v := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a u := by simp [Finset.smul_sum]

lemma Independent.injective (h : Independent r x) (hs : S ≤ low K r) :
    Function.Injective (combine x S) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro u hu
  have eq : ∑ i, x i * (u i : K[X]) = 0 := hu
  have hit := h (fun i => u i) (fun i => mem_low.mp (hs (u i).property)) eq
  rw [Submodule.mem_bot]
  exact funext fun i => Subtype.ext (hit i)

lemma Independent.rank (h : Independent r x) (hs : S ≤ low K r)
    (hv : FiniteDimensional K V) (le : family x * S ≤ V) :
    n*finrank K S ≤ finrank K V := by
  have sub : (combine x S).range ≤ V := by
    rintro _ ⟨u,rfl⟩
    apply le
    change ∑ i, x i * (u i : K[X]) ∈ family x * S
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mul_mem_mul (subset_span (Set.mem_range_self _)) (u i).property
  have he := Submodule.finrank_mono sub
  have := ((low_bound K r).mono hs).finite
  rw [LinearMap.finrank_range_of_inj (h.injective hs),Module.finrank_pi_fintype] at he
  simpa using he

lemma Independent.size (h : Independent r x) : finrank K (family x) = n := by
  have hu : Bound (family x) n := by simpa [family] using columns x
  have hd : (1 : Space K) ≤ low K r := Submodule.one_le.mpr (mem_low.mpr (by simp))
  have he := h.rank hd hu.finite (Submodule.mul_one _).le
  rw [Submodule.one_eq_span,finrank_span_singleton one_ne_zero,mul_one] at he
  exact le_antisymm hu.le he

lemma mul_le_left (h : S ≤ U) : V*S ≤ V*U :=
  Submodule.mul_le.mpr fun _ hp _ hq => Submodule.mul_mem_mul hp (h hq)

theorem Cut.independence (cut : Cut k l r c V U E) (h : Independent r x)
    (hx : ∀ i, x i ∈ V) :
    (2*l+1)*n + 2*(r+c) ≤ 2*totalCost (k+l)+(2*l+1) := by
  let S := family x
  let L := S*U ⊓ low K r
  have inc : family x ≤ V := Submodule.span_le.mpr (Set.range_subset_iff.mpr hx)
  have left := cut.low_product inc
  rw [h.size] at left
  have right := (symmetric_square x).mul cut.right
  have le : family x * L ≤ family x * family x * U := by
    rw [mul_assoc]
    exact mul_le_left inf_le_left
  have prod := (h.rank (S := L) inf_le_right right.finite le).trans right.le
  change n * finrank K L ≤ (triangle n).card * (2*l+1) at prod
  change r+c+n*(2*l+1) ≤ totalCost (k+l) + finrank K L at left
  have card := triangle_card n
  by_cases hn : n = 0
  · have h₁ := cut.reverse_size
    have h₂ := Nat.mul_le_mul_left (k+2) cut.right.le
    subst n
    omega
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hn)
  nlinarith only [Nat.mul_le_mul_left n left,prod,congrArg (fun a => a*(2*l+1)) card]

end
end MultiplicationBudget.CutRanks
