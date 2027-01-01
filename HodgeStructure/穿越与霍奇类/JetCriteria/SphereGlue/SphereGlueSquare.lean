import SphereGlueBase

/-! Take one table lifting the given tables modulo the squares of their ideals. -/
noncomputable section
namespace SphereGlue

variable {R K I : Type*} [CommRing R]

theorem choose_table [Finite I] (f : I → K → R)
    (hp : Pairwise (fun i j => IsCoprime (rows (f i)) (rows (f j)))) :
    ∃ F : K → R, ∀ i k, F k - f i k ∈ rows (f i) ^ 2 := by
  classical
  let J : I → Ideal R := fun i => rows (f i) ^ 2
  have hJ : Pairwise (Function.onFun IsCoprime J) :=
    fun _ _ h => (hp h).pow
  have col (k : K) : ∃ a : R, ∀ i, a - f i k ∈ J i := by
    obtain ⟨a,ha⟩ := Ideal.pi_quotient_surjective hJ
      (fun i => Ideal.Quotient.mk (J i) (f i k))
    exact ⟨a, fun i => Ideal.Quotient.eq.mp (ha i)⟩
  choose F hF using col
  exact ⟨F, fun i k => hF k i⟩

theorem rows_le {f F : K → R} (h : ∀ k, F k - f k ∈ rows f ^ 2) :
    rows F ≤ rows f := by
  apply Ideal.span_le.mpr
  rintro _ ⟨k,rfl⟩
  have h' : F k - f k ∈ rows f := Ideal.pow_le_self (by decide : 2 ≠ 0) (h k)
  simpa using (rows f).add_mem h' (entry f k)

theorem square_row [Fintype K] {f : K → R} {x : R} (h : x ∈ rows f ^ 2) :
    ∃ a : K → R, (∀ k, a k ∈ rows f) ∧ ∑ k, a k * f k = x := by
  rw [sq] at h
  change x ∈ (rows f : Ideal R) • (rows f : Submodule R R) at h
  refine Submodule.smul_induction_on h ?_ ?_
  · intro u hu v hv
    obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hv
    refine ⟨fun k => u * c k, fun k => (rows f).mul_mem_right _ hu, ?_⟩
    simp only [mul_assoc, ← Finset.mul_sum, hc, smul_eq_mul]
  · intro x y hx hy
    obtain ⟨a,ha,hx⟩ := hx
    obtain ⟨b,hb,hy⟩ := hy
    exact ⟨fun k => a k + b k, fun k => (rows f).add_mem (ha k) (hb k),
      by simp only [add_mul, Finset.sum_add_distrib, hx, hy]⟩

end SphereGlue
