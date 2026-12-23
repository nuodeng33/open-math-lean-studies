module

public import ProjectiveSections.Minimal

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

variable {K : Type} [Field K] {R : Subring K} {I : Ideal R}
  {M : Submodule R K} {H : Finset K} {z : K} {O : ValuationSubring K}

/-- Every prescribed affine tuple is the reduction of the
corresponding coordinate ratios in some dominating valuation. -/
theorem Minimal.interpolate [DecidableEq K] (h : Minimal M I H) (hz : z ∈ H)
    (a : ↥(H.erase z) → R) :
    ∃ B : ValuationSubring K, Point M I B z ∧
      ∀ i : ↥(H.erase z), i.val/z-(a i:K) ∈ B.nonunits := by
  let u : ↥(H.erase z) → K := fun i => i.val-(a i:K)*z
  let G := Finset.univ.image u
  have short : G.card < H.card := by
    apply Finset.card_image_le.trans_lt
    rw [Finset.card_univ,Fintype.card_coe]
    exact Finset.card_erase_lt_of_mem hz
  have mem : ∀ x ∈ G, x ∈ M := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact M.sub_mem (h.inside _ (Finset.mem_of_mem_erase i.property))
      (M.smul_mem (a i) (h.inside _ hz))
  have bad : ¬ ∀ B w, Point M I B w → ∃ x ∈ G, x/w ∉ B.nonunits :=
    fun yes => short.not_ge (h.best G ⟨mem,yes⟩)
  push Not at bad
  obtain ⟨B,w,point,vanish⟩ := bad
  have zero (i : ↥(H.erase z)) : u i/w ∈ B.nonunits :=
    vanish _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have unit : z/w ∉ B.nonunits := by
    intro no
    obtain ⟨x,hx,live⟩ := h.cover B w point
    by_cases he : x = z
    · exact live (he ▸ no)
    let i : ↥(H.erase z) := ⟨x,Finset.mem_erase.mpr ⟨he,hx⟩⟩
    have eq : x/w = u i/w+(a i:K)*(z/w) := by
      change x/w = (x-(a i:K)*z)/w+(a i:K)*(z/w)
      rw [sub_div,mul_div_assoc,sub_add_cancel]
    exact live (eq.symm ▸ B.nonunits.add_mem (zero i) (small_mul (point.above.base
      (a i).property) no))
  have q := point.change (h.inside z hz) unit
  refine ⟨B,q,?_⟩
  intro i
  have wn := point.nz
  have zn := q.nz
  rw [show i.val/z-(a i:K) = (z/w)⁻¹*(u i/w) by unfold u; field_simp]
  exact small_mul (unscale unit).2 (zero i)

end
end MultiplicationBudget.ProjectiveSections
