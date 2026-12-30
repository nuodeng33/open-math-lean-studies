import ReuseRoots

noncomputable section
namespace Reuse
open Module
open scoped Classical
variable {K V W J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype J]

def emit (s : J → Dual K V) (y : J → W) : V →ₗ[K] W where
  toFun z := ∑ j, s j z • y j
  map_add' x z := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c z := by simp [Finset.smul_sum,mul_smul]

variable {x : J → V} {s : J → Dual K V}

theorem output (hit : ∀ i, s i (x i) = 1)
    (miss : ∀ i j, i ≠ j → s i (x j) = 0) (y : J → W) (i : J) :
    emit s y (x i) = y i := by
  change ∑ j, s j (x i) • y j = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [hit i,one_smul]
  · intro j _ hji
    rw [miss j i hji,zero_smul]

theorem exact_price (hit : ∀ i, s i (x i) = 1)
    (miss : ∀ i j, i ≠ j → s i (x j) = 0) :
    finrank K (hull K x) = Fintype.card J :=
  finrank_span_eq_card (independent_of_readers x s hit miss)

end Reuse
end
