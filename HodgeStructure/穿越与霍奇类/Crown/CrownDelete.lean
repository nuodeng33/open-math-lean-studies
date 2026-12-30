import CrownMeet

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {h r : ℕ} {M : Ideal ℤ[X]} {S : Finset ℕ} {a : ℤ[X]}
   {ι : Type} [Fintype ι]

def away (h : ℕ) (M : Ideal ℤ[X]) := ∏ j ∈ signs h \ meets h M, cyclotomic j ℤ

theorem away_nonzero (h : ℕ) (hM : M.IsMaximal) : away h M ∉ M := by
  let _ := hM.isPrime
  intro hd
  obtain ⟨i,hi,hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hd
  exact (mem_sdiff.mp hi).2 (meets_iff.mpr ⟨(mem_sdiff.mp hi).1,hj⟩)

theorem away_member {i : ℕ} (hi : i ∈ signs h) (hj : i ∉ meets h M) :
    away h M ∈ cycl i :=
  Ideal.mem_span_singleton.mpr (dvd_prod_of_mem _ (mem_sdiff.mpr ⟨hi,hj⟩))

theorem sector (hh : 0 < h) (hs : S ⊆ signs h) (hc : S.card ≤ r)
    (ha : ∀ j ∈ signs h, j ∉ S → a ∈ cycl j) (z : ι → ℤ[X]) :
    a ∈ multipliers (relations z (law h)) (r+1) := by
  apply transfer (J := layers cycl S) _ _ _ z
  · rw [split_law hh]
    exact fun _ hx => in_layer.mpr fun _ hi => in_layer.mp hx _ (hs hi)
  · intro P hP
    classical
    refine ⟨S.toList.map cycl,by simpa using hc,?_,?_⟩
    · intro J hJ
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hJ
      exact integer_branch hP (positive_order (hs (mem_toList.mp hi)))
    · intro x hx
      refine ⟨1,hP.isPrime.one_notMem,?_⟩
      rw [one_mul,in_layer]
      exact fun j hj => hx (cycl j) (List.mem_map.mpr ⟨j,mem_toList.mpr hj,rfl⟩)
  · intro x hx
    rw [split_law hh,in_layer]
    intro i hi
    by_cases h : i ∈ S
    · exact (cycl i).mul_mem_left _ (in_layer.mp hx _ h)
    · exact Ideal.mul_mem_right _ _ (ha i hi h)

theorem fewer (hh : 0 < h) (hc : (meets h M).card ≤ r) (z : ι → ℤ[X]) :
    away h M * a ∈ multipliers (relations z (law h)) (r+1) := by
  apply sector hh (fun _ hi => (meets_iff.mp hi).1) hc _ z
  exact fun _ hi hj => Ideal.mul_mem_right _ _ (away_member hi hj)

theorem delete_one (hh : 0 < h) (hc : (meets h M).card = r+1) (z : ι → ℤ[X])
    {j : ℕ} (hj : j ∈ meets h M) (ha : a ∈ cycl j) :
    away h M * a ∈ multipliers (relations z (law h)) (r+1) := by
  apply sector hh (S := (meets h M).erase j) _ _ _ z
  · exact fun _ hi => (meets_iff.mp (mem_of_mem_erase hi)).1
  · rw [card_erase_of_mem hj,hc,Nat.add_sub_cancel]
  · intro i hi hn
    by_cases he : i = j
    · subst i
      exact (cycl j).mul_mem_left _ ha
    · exact Ideal.mul_mem_right _ _ (away_member hi (fun h => hn (mem_erase.mpr ⟨he,h⟩)))

end
end LocalArity
