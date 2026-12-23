module

public import StructureCompetition.SignedGluing.OcticRows

/-!
# The triple identity of the sixteen-plus-eight case

FIVE-JOINT.md §1. The monic leading readout differs from three
octic factors by terms invisible in the chosen logarithmic rows.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {V U : Reg} {H S f g : ℝ[X]}

theorem sixteen_triple (h : SixteenModel U V H S)
    (hf : f ∈ overSixteen U S) (hg : g ∈ U)
    (ht : f.coeff 24 = 1) (h₈ : g.coeff 8 = 1) :
    logDrops 24 f = (3:ℝ) • logDrops 8 g := by
  obtain ⟨R,hR,hf'⟩ := over_decompose hf
  have hu := (aligned_iff.mp (h.lower hR)).1
  have hr : MonicBlock 2 R := by
    have hz := aligned_remainder hf' (Or.inr (by decide : 16 < 24))
    rw [coeff_sub,ht,show 24=16+8 from rfl,
      coeff_mul_add_eq_of_natDegree_le h.top.degree.le hu,h.top.2,one_mul] at hz
    exact ⟨h.lower hR,(sub_eq_zero.mp hz).symm⟩
  have old (d : ℝ[X]) (hd : d ∈ U) (he : d.coeff 8 = 1) :
      logDrops 8 d = logDrops 8 H := by
    rw [h.old] at hd
    exact logDrops_eq (k:=1) (by decide) (by rw [aligned_one]; exact octic_old h.octic hd he)
  have hs : logDrops 16 S = logDrops 8 H + logDrops 8 H :=
    (logDrops_eq (k:=3) (by decide) (aligned_mono (i:=2) (by decide) h.square)).trans
      (logDrops_mul (i:=2) (j:=2) (by decide) (by decide) h.octic h.octic)
  have hx : logDrops 24 f = logDrops 16 S + logDrops 8 R :=
    (logDrops_eq (k:=5) (by decide) (aligned_mono (i:=4) (by decide) hf')).trans
      (logDrops_mul (i:=4) (j:=2) (by decide) (by decide) h.top hr)
  rw [hx,hs,old _ hR hr.2,old _ hg h₈]
  module

theorem FiveTrace.sixteen (A : FiveTrace V) (ht : A.data.T.height = 16)
    (hf : f ∈ A.output) (hg : g ∈ V) (hp : f.coeff 24 = 1) (hc : f.coeff 23 = 0)
    (hd : g.natDegree = 8) (h₈ : g.coeff 8 = 1) :
    logDrops 24 f = (3:ℝ) • logDrops 8 g := by
  obtain ⟨_,h⟩ := A.data.mean_octic ht (A.center hf hp hc)
  have h₁ := augment_le (h.upper.trans le_sup_right) (h.product A.left A.right A.top.le)
  exact sixteen_triple h (h₁ hf) ((A.data.T.drop hg).resolve_right (by omega)) hp h₈

end
end StructureCompetition.SignedGluing
