module

public import ProjectiveSections.Generic

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open IsLocalRing

variable {K : Type} [Field K] {R : Subring K} {I : Ideal R}
  {M : Submodule R K} {H : Finset K} {z : K} {B : ValuationSubring K}

def red (B : ValuationSubring K) (x : K) (hx : x ∈ B) : ResidueField B := residue B ⟨x,hx⟩

lemma red_zero {x : K} (hx : x ∈ B) : red B x hx = 0 ↔ x ∈ B.nonunits :=
  (residue_eq_zero_iff _).trans ValuationSubring.coe_mem_nonunits_iff.symm

lemma red_eq {x y : K} (hx : x ∈ B) (hy : y ∈ B) :
    red B x hx = red B y hy ↔ x-y ∈ B.nonunits := by
  rw [←sub_eq_zero,red,red,←map_sub,residue_eq_zero_iff]
  exact ValuationSubring.coe_mem_nonunits_iff.symm

def affine (M : Submodule R K) (z : K) :=
  Subring.closure ((R : Set K) ∪ (fun w => w/z) '' (M : Set K))

lemma into : R ≤ affine M z := fun _ hx => Subring.subset_closure (.inl hx)

lemma member {w : K} (hw : w ∈ M) : w/z ∈ affine M z :=
  Subring.subset_closure (.inr ⟨w,hw,rfl⟩)

lemma Point.includes (p : Point M I B z) : affine M z ≤ B.toSubring := by
  apply Subring.closure_le.mpr
  rintro _ (h|⟨w,hw,rfl⟩)
  · exact p.above.base h
  exact p.into _ hw

variable [DecidableEq K]

def ratios (h : Minimal M I H) (z : K) (i : ↥(H.erase z)) : affine M z :=
  ⟨i.val/z,member (h.inside _ (Finset.mem_of_mem_erase i.property))⟩

lemma Minimal.affine_dense (h : Minimal M I H) (hz : z ∈ H) :
    Interpolates I (ratios h z) := by
  intro a
  obtain ⟨O,p,agree⟩ := h.interpolate hz a
  refine ⟨O,p.above,p.includes,fun i => ?_⟩
  exact (red_eq (p.into _ (h.inside _ (Finset.mem_of_mem_erase i.property)))
    (p.above.base (a i).property)).mpr (agree i)

theorem Minimal.independent [I.IsMaximal] [Infinite (R ⧸ I)] (h : Minimal M I H)
    (hz : z ∈ H) (nz : z ≠ 0) :
    ∃ (O : ValuationSubring K) (p : Point M I O z),
      Independent p.above (fun i : ↥(H.erase z) =>
        red O (i.val/z) (p.into _ (h.inside _ (Finset.mem_of_mem_erase i.property)))) := by
  obtain ⟨O,e,u,good⟩ := generic into (h.affine_dense hz)
  exact ⟨O,⟨e,h.inside _ hz,nz,fun _ hw => u (member hw)⟩,good⟩

end
end MultiplicationBudget.ProjectiveSections
