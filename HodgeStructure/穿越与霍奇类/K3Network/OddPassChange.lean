import OddPassKos

namespace KSOdd

variable {R ι : Type*} [CommRing R]

theorem skew_zero (s : Finset ι) {H : ι → ι → R} (h : Skew H) (x : ι → R) :
    ∑ i ∈ s, (∑ j ∈ s, H i j * x j) * x i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,h.1 i,zero_mul,zero_add,add_mul,
      Finset.sum_add_distrib,ih,add_zero]
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero ?_
    intro j _
    rw [h.2 i j]
    ring

variable [Fintype ι]

theorem sum_adjust {x y : ι → R} {H : ι → ι → R} (h : Skew H)
    (hz : (∑ i, (x i + y i)) = 0) :
    ∑ i, (Adjust x H i * x i + y i) = 0 := by
  have he : ∀ i, Adjust x H i * x i + y i =
      (∑ j, H i j * x j) * x i + (x i + y i) :=
    fun _ => by unfold Adjust; ring
  simp only [he]
  rw [Finset.sum_add_distrib,skew_zero _ h x,hz,add_zero]

theorem near_adjust {I : Ideal R} {x : ι → R} (hx : ∀ i, x i ∈ I)
    (H : ι → ι → R) (i : ι) : One I (Adjust x H i) := by
  unfold One Adjust
  rw [add_sub_cancel_left]
  exact I.sum_mem fun _ _ => I.mul_mem_left _ (hx _)

theorem shrink {I : Ideal R} (hi : I ≤ Ring.jacobson R)
    {x : ι → R} (hx : ∀ i, x i ∈ I) (y b l : ι → R)
    (hs : ∀ i, l i - b i ∈ cut x y l) : cut x y l ≤ cut x y b := by
  have hf : (cut x y l).FG := by
    exact Submodule.fg_span (Set.finite_range _)
  refine Submodule.le_of_le_smul_of_le_jacobson hf hi ?_
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change l i*x i + y i ∈ cut x y b ⊔ I • cut x y l
  rw [show l i*x i + y i = b i*x i+y i + x i*(l i-b i) by ring]
  exact Submodule.add_mem_sup (generator x y b i)
    (Submodule.smul_mem_smul (hx i) (hs i))

theorem prepare {x y l : ι → R} (hz : (∑ i, (x i + y i)) = 0)
    (hr : RegularModulo x (cut x y l)) :
    ∃ H : ι → ι → R, Skew H ∧
      ∀ i, l i - Adjust x H i ∈ cut x y l := by
  let u := fun i => l i - 1
  have hu : ∑ i, u i*x i ∈ cut x y l := by
    simp only [show ∀ i, u i*x i = (l i*x i + y i) - (x i+y i)
                             from fun _ => by unfold u; ring,
      Finset.sum_sub_distrib,hz,sub_zero]
    exact (cut x y l).sum_mem fun i _ => generator x y l i
  obtain ⟨H,hH,hs⟩ := koszul hr Finset.univ u hu
  exact ⟨H,hH,fun i => by
    unfold Adjust
    rw [← sub_sub]
    exact hs i (Finset.mem_univ i)⟩

end KSOdd
