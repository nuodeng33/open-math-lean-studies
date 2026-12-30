import CrestCollide
import CrestInteger

namespace LocalArity
open Finset Polynomial
noncomputable section
variable {h r : ℕ}

def meets (h : ℕ) (M : Ideal ℤ[X]) : Finset ℕ := by
  classical
  exact (signs h).filter (fun j => cyclotomic j ℤ ∈ M)

theorem meets_iff {j : ℕ} {M : Ideal ℤ[X]} :
    j ∈ meets h M ↔ j ∈ signs h ∧ cyclotomic j ℤ ∈ M := by
  classical
  exact mem_filter

theorem at_point (hh : 0 < h) (hr : below h r) (M : Ideal ℤ[X]) (hM : M.IsMaximal) :
    branches M (law h) (r+1) := by
  classical
  let S := meets h M
  have hc : S.card ≤ r+1 := collide_max hh hr (fun _ ha => (meets_iff.mp ha).1)
    hM (fun _ ha => (meets_iff.mp ha).2)
  refine ⟨S.toList.map cycl,by simpa using hc,?_,?_⟩
  · intro J hJ
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hJ
    exact integer_branch hM (positive_order (meets_iff.mp (mem_toList.mp hi)).1)
  · intro a ha
    let d := ∏ j ∈ signs h \ S, cyclotomic j ℤ
    refine ⟨d,?_,?_⟩
    · let _ := hM.isPrime
      intro hd
      obtain ⟨i,hi,hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hd
      exact (mem_sdiff.mp hi).2 (meets_iff.mpr ⟨(mem_sdiff.mp hi).1,hj⟩)
    · rw [split_law hh,in_layer]
      intro i hi
      by_cases hm : i ∈ S
      · exact (cycl i).mul_mem_left _ (ha _ (List.mem_map.mpr ⟨i,mem_toList.mpr hm,rfl⟩))
      · rw [mul_comm]
        apply (cycl i).mul_mem_left
        exact Ideal.mem_span_singleton.mpr (dvd_prod_of_mem _ (mem_sdiff.mpr ⟨hi,hm⟩))

theorem signed_upper (hh : 0 < h) (hr : below h r) {ι : Type} [Fintype ι] (z : ι → ℤ[X]) :
    localRows (relations z (law h)) (r+2) = relations z (law h) :=
  arity (at_point hh hr) z

end
end LocalArity
