module

public import StructureCompetition.PencilSelection.MovingFifth

/-!
# Two arbitrary gates after a convergent four-gate prefix

ONE-DIRECTION-SHARED.md §4. Project the sixth readout only after
choosing the full fifth space. Both factors at gate six may use the
new direction with entirely unrestricted coefficients.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {A G : ℝ[X]} {V4 V5 V6 : ℕ → Reg}

theorem IsolatedPair.sixth_impossible (h : IsolatedPair P A G) (hn : NormalPrefix P V4)
    (h5 : ∀ᶠ n in atTop, Program (V4 n) 1 (V5 n))
    (h6 : ∀ᶠ n in atTop, Program (V5 n) 1 (V6 n))
    (ha : Approaches V5 A) (hg : Approaches V6 G) : False := by
  obtain ⟨B,hb,he⟩ := hn.along
  obtain ⟨p,hp,hm⟩ := ha
  obtain ⟨q,hq,hq'⟩ := hg
  have ha : A ∉ (reference P).v := by
    rw [reference_v]
    exact above_bound (bounded_V P) (by rw [h.standard.deg1];decide)
  have hf := hb.track_v.stable.fresh hp ha
  have hu : ∀ᶠ n in atTop, Program (B n).v 1 (V5 n) := by
    filter_upwards [he,h5] with n ht hv
    rwa [← ht]
  have ht := (hu.and hm).mono fun _ hs => gate_product hs.1 hs.2
  obtain ⟨π,hπ,hl⟩ := h.delete hb hp hq
  have hd := h.no_second hb hp hl ht
  obtain ⟨n,hi,hm,hf,hπ,h6,hq',hd⟩ :=
    (hu.and (hm.and (hf.and (hπ.and (h6.and (hq'.and hd)))))).exists
  have hs := gate_square hi (e_v _ (D_one _)) hm
  rw [gate_generated hi hm hf] at h6
  obtain ⟨c,hc⟩ := hπ.project_product hs (gate_product h6 hq')
  exact hd c hc

end
end StructureCompetition.PencilSelection
