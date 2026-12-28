module

public import StructureCompetition.BinaryForms.Symmetry

/-! Reflected neighbors are equidistant. This holds for the gap across the projective boundary as well. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {b p s q : ℝ} {S : Finset ℝ} {w : ℝ → ℝ}

theorem Lift.reflect_erase (h : Lift d P b S w) (hc : 3≤S.card)
    (hn : Nonconstant d P) (ht : b+π∈S) {x : ℝ} (hx : x∈S.erase (b+π)) :
    b+π+b-x∈S.erase (b+π) := by
  obtain ⟨ne,hy⟩ := Finset.mem_erase.mp hx
  have hl := h.loc _ hy
  obtain ⟨he,hv⟩ := reflect_open (show x∈Ioo b (b+π) from ⟨hl.1,lt_of_le_of_ne hl.2 ne⟩)
  rw [←he]
  refine Finset.mem_erase.mpr ⟨hv.2.ne,?_⟩
  rw [(h.reflects hc hn ht).1]
  exact Finset.mem_image_of_mem _ hy

theorem Lift.neighbor_sum (h : Lift d P b S w) (hc : 3≤S.card) (hn : Nonconstant d P)
    (hs : s∈S) (hr : (rest S s).Nonempty) :
    (rest S s).min' hr+(rest S s).max' hr=2*s+π := by
  have hg : 3≤(S.image (chart s)).card :=
    (Finset.card_image_of_injOn (chart_inj h.loc _)).symm ▸ hc
  have f := h.shift s
  let T := rest S s
  have lo : s+π+s-T.max' hr ∈ T := f.reflect_erase hg hn (chart_top hs) (T.max'_mem hr)
  have hi : s+π+s-T.min' hr ∈ T := f.reflect_erase hg hn (chart_top hs) (T.min'_mem hr)
  change T.min' hr+T.max' hr=_
  linarith only [T.min'_le _ lo,T.le_max' _ hi]

theorem Lift.adjacent_width (h : Lift d P b S w) (hc : 3≤S.card) (hn : Nonconstant d P)
    (hp : Gap S (p,s)) (hq : Gap S (s,q)) : s-p=q-s := by
  have h₀ := rest_card h.loc hp.right
  have hr : (rest S s).Nonempty := Finset.card_pos.mp (by rw [h₀];omega)
  have hv := h.neighbor_sum hc hn hp.right hr
  rw [prev_max h.loc hp hr,next_min h.loc hq hr] at hv
  linarith only [hv]

theorem Lift.closing_width (h : Lift d P b S w) (hc : 3≤S.card) (hn : Nonconstant d P)
    (hg : S.Nonempty) (hp : Gap S (p,S.max' hg)) :
    S.max' hg-p=S.min' hg+π-S.max' hg := by
  have h₀ := rest_card h.loc hp.right
  have hr : (rest S (S.max' hg)).Nonempty := Finset.card_pos.mp (by rw [h₀];omega)
  have hv := h.neighbor_sum hc hn hp.right hr
  rw [prev_max h.loc hp hr,wrap_min h.loc hg hp hr] at hv
  linarith only [hv]

end
end StructureCompetition.BinaryForms
