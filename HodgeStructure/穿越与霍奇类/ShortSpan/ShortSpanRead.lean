import ShortSpanChoose

namespace ShortSpan

open Module

variable {I J : Type*} [Fintype I]

def form (a : I → ℤ) : Dual ℚ (I → ℚ) where
  toFun x := ∑ i, (a i : ℚ) * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def lift (z : I → ℤ) (i : I) := (z i : ℚ)
def value (a z : I → ℤ) := ∑ i, a i * z i

theorem read (a z : I → ℤ) : form a (lift z) = (value a z : ℚ) := by
  change ∑ i, (a i : ℚ) * lift z i = _
  simp [lift, value]

theorem sub_read (a x y : I → ℤ) :
    form a (lift (x - y)) = (value a x : ℚ) - (value a y : ℚ) := by
  rw [read]
  simp [value, mul_sub, Finset.sum_sub_distrib]

def rows (A : J → I → ℤ) :=
  Submodule.span ℚ (Set.range (fun j => form (A j)))

def full (A : J → I → ℤ) := (rows A).dualCoannihilator

theorem rank_balance (A : J → I → ℤ) :
    finrank ℚ (rows A) + finrank ℚ (full A) = Fintype.card I := by
  rw [full, Subspace.finrank_add_finrank_dualCoannihilator_eq, finrank_pi]

theorem full_test (A : J → I → ℤ) (x : I → ℚ) :
    x ∈ full A ↔ ∀ j, form (A j) x = 0 := by
  rw [full, Submodule.mem_dualCoannihilator]
  constructor
  · intro h j
    exact h _ (Submodule.subset_span ⟨j, rfl⟩)
  intro h f hf
  have hi : rows A ≤ LinearMap.ker (Dual.eval ℚ (I → ℚ) x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (h j)
  exact LinearMap.mem_ker.mp (hi hf)

end ShortSpan
