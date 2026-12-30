import KSFinalMixed

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



theorem plain_central (t : ℚ) (ht : t ≠ 0) (P : O) (hp : P ∈ plainLetters) :
    transport t * P = P * transport t := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  rcases hp with rfl|rfl|⟨z,hz,h⟩
  · exact (transport_dual t ht x).symm
  · rw [LinearMap.smulRight_apply,LinearMap.smulRight_apply,transport_trace t ht,
      map_smul,transport_fixed t ht 1 (by rw [mul_one,one_mul])]
  · have hh := transport_fixed t ht z (D_central z hz)
    rcases h with rfl|rfl
    · change transport t (z*x) = z*transport t x
      rw [transport_mul t ht,hh]
    · change transport t (x*z) = transport t x*z
      rw [transport_mul t ht,hh]

theorem unmarked_equivariant (P : O) (hp : P ∈ unmarked) : equivariant P := by
  intro t ht x
  have h : unmarked ≤ Subalgebra.centralizer ℚ ({transport t} : Set O) := by
    apply Algebra.adjoin_le
    intro A ha
    rw [SetLike.mem_coe,Subalgebra.mem_centralizer_iff,Set.forall_mem_singleton]
    rcases ha with rfl|ha
    · exact LinearMap.ext (transport_read t ht.ne')
    · exact plain_central t ht.ne' A ha
  have hm := (Subalgebra.mem_centralizer_iff ℚ).mp (h hp) _ (Set.mem_singleton _)
  exact DFunLike.congr_fun hm.symm x

theorem full_barrier {d : ℚ} (hd : d ≠ 0) (e : ℚ) (he : 0 ≤ e) :
    (∀ A ∈ unmarked, equivariant A) ∧
    ((∃ A ∈ plain, euclidean.within A (wanted d) e) ↔ max |d| |d|⁻¹ / 2 ≤ e) ∧
    ((∃ A ∈ unmarked, euclidean.within A (wanted d) e) ↔ max |d| |d|⁻¹ / 2 ≤ e) ∧
    ((∃ A : QMat → QMat, equivariant A ∧ nonlinearError A d e) ↔
      max |d| |d|⁻¹ / 2 ≤ e) ∧
    ((∃ A : QMat → QMat, euclidean.pairedScaling plus minus A ∧ nonlinearError A d e) ↔
      max |d| |d|⁻¹ / 2 ≤ e) :=
  ⟨unmarked_equivariant,plain_threshold hd e he,repeated_threshold hd e he,
    (nonlinear_threshold hd e he).2,(nonlinear_threshold hd e he).1⟩

end Actual

end
end KSFinal
