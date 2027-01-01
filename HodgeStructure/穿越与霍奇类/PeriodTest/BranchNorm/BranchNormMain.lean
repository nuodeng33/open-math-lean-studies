import BranchNormProduct

namespace BranchNorm

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The unit product need only be a square modulo the pair equations.
One lifts the root arbitrarily, without asking for a root in R. -/
theorem local_lift (I : Ideal R) (hi : I ≤ Ring.jacobson R)
    (f g c d : ι → R)
    (hf : ∀ i, f i ∈ I) (hg : ∀ i, g i ∈ I)
    (hc : ∀ i, IsUnit (c i)) (hd : ∀ i, IsUnit (d i))
    (hs : ∃ s : R, s^2 - (∏ i, c i * d i) ∈
          Ideal.span (Set.range fun i => c i * f i + d i * g i)) :
    ∃ C D : ι → R,
      (∀ i, IsUnit (C i) ∧ IsUnit (D i) ∧ C i - c i ∈ I ∧ D i - d i ∈ I ∧
            C i * f i + D i * g i = c i * f i + d i * g i) ∧
      ∃ z : R, (∏ i, C i * D i) = z^2 := by
  obtain ⟨s, hs⟩ := hs
  have hu : IsUnit (∏ i, c i * d i) :=
    IsUnit.prod_univ_iff.mpr fun i => (hc i).mul (hd i)
  obtain ⟨h,eq⟩ := normalize _ hu hs
  obtain ⟨x,y,hxy,he⟩ := block (fun i => c i * f i) (fun i => d i * g i) h hi
    (fun i => I.mul_mem_left _ (hf i)) (fun i => I.mul_mem_left _ (hg i)) Finset.univ
  refine ⟨fun i => x i * c i, fun i => y i * d i, ?_,
          s * ∏ i, y i, corrected_product eq he⟩
  intro i
  obtain ⟨hx,hy,hh⟩ := hxy i (Finset.mem_univ _)
  obtain ⟨xc,xcI⟩ := scaled hi hx (hc i)
  obtain ⟨yd,ydI⟩ := scaled hi hy (hd i)
  exact ⟨xc,yd,xcI,ydI,by simpa only [mul_assoc] using hh⟩

end BranchNorm
