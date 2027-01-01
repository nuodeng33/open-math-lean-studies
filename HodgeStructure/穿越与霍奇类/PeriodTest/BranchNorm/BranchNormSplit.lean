import BranchNormProduct

/-! Exact adjustment of the equations before restricting to the base D. -/

namespace BranchNorm

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]

theorem add_unit {I : Ideal R} (hi : I ≤ Ring.jacobson R)
    {x u : R} (h : x-u ∈ I) (hu : IsUnit u) : IsUnit x := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  have hnear : x*v-1 ∈ I := by
    rw [← hv, ← sub_mul]
    exact I.mul_mem_right _ h
  rw [show x = (x*v)*u by rw [mul_assoc, mul_comm v, hv, mul_one]]
  exact (near_unit hi hnear).mul hu

theorem row_witness {x : R} {I : Ideal R} (h : κ → R)
    (hx : x ∈ Ideal.span (Set.range h) ⊔ I) :
    ∃ a : κ → R, x - (∑ j, a j * h j) ∈ I := by
  obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hb
  exact ⟨a,by rw [ha,add_sub_cancel_left]; exact hc⟩

theorem split_change (f b : ι → R) (h g : κ → R) (a : ι → κ → R) :
    (∑ j, h j * (g j + ∑ i, a i j * f i)) +
      (∑ i, (b i - ∑ j, a i j * h j) * f i) =
    (∑ j, h j * g j) + ∑ i, b i * f i := by
  have he : (∑ j, h j * ∑ i, a i j * f i) =
      ∑ i, (∑ j, a i j * h j) * f i := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_add,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [he]
  ring

theorem adjust (I : Ideal R) (hi : I ≤ Ring.jacobson R)
    (f b u : ι → R) (h g : κ → R)
    (hf : ∀ i, f i ∈ I) (hu : ∀ i, IsUnit (u i))
    (hb : ∀ i, b i - u i ∈ Ideal.span (Set.range h) ⊔ I) :
    ∃ (G : κ → R) (c : ι → R),
     (∀ j, G j - g j ∈ I) ∧ (∀ i, c i - u i ∈ I ∧ IsUnit (c i)) ∧
     (∑ j, h j * G j) + (∑ i, c i * f i) =
       (∑ j, h j * g j) + ∑ i, b i * f i := by
  choose a ha using fun i => row_witness h (hb i)
  refine ⟨fun j => g j + ∑ i, a i j * f i, fun i => b i - ∑ j, a i j * h j,
    ?_, ?_, split_change f b h g a⟩
  · intro j
    rw [add_sub_cancel_left]
    exact I.sum_mem fun i _ => I.mul_mem_left _ (hf i)
  · intro i
    have e := ha i
    rw [sub_right_comm] at e
    exact ⟨e, add_unit hi e (hu i)⟩

end BranchNorm
