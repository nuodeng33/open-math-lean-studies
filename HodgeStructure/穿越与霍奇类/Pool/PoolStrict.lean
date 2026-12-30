import PoolMeasure

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ι → ℝ} {x : ι → ℝ}

theorem strict_point [Nontrivial ι] (Z : Matrix ι ι ℝ) (h : 1 ≤ |Z.det|)
    (hd : ∀ i, 0 ≤ d i) (hh : ∃ i, 0 < d i) :
    ∃ (m : ι → ℤ) (x : ι → ℝ), m ≠ 0 ∧ x ∈ region d ∧
      Z *ᵥ x = castVec m := by
  let b := Pi.basisFun ℝ ι
  let F := ZSpan.fundamentalDomain b
  let f := Z.mulVecLin
  have hf : volume F = 1 := by
    rw [show F = _ from ZSpan.fundamentalDomain_pi_basisFun,Real.volume_pi_Ico]
    simp
  have hm : volume F * 2 ^ finrank ℝ (ι → ℝ) < volume (f '' region d) := by
    rw [hf,one_mul,Measure.addHaar_image_linearMap]
    have hz : 1 ≤ ENNReal.ofReal |LinearMap.det f| := by
      rw [Matrix.det_mulVecLin]
      exact ENNReal.one_le_ofReal.mpr h
    exact (more_volume hd hh).trans_le (le_mul_of_one_le_left (by positivity) hz)
  have hn : ∀ p ∈ f '' region d, -p ∈ f '' region d := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,flip hx,map_neg _ _⟩
  let _ : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  obtain ⟨z,hz,x,hx,hzx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hn ((convex_region hd).linear_image f) hm
  have hp : ∀ i : ι, ∃ v : ℤ, (v : ℝ) = (z.val i) :=
    fun i => (b.mem_span_iff_repr_mem ℤ _).mp z.property i
  choose m hmi using hp
  have he : castVec m = z.val := funext hmi
  refine ⟨m,x,?_,hx,hzx.trans he.symm⟩
  intro h0
  apply hz
  apply Subtype.ext
  rw [← he,h0]
  ext i
  simp [castVec]

end
end TestCost
