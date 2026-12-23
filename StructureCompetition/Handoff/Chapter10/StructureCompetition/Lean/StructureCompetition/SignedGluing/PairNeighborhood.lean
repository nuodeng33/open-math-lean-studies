module

public import StructureCompetition.SignedGluing.BothSides

/-!
# The local obstruction in the space of raw joint readouts

SIGNED-GLUING.md §3. A single coefficient neighborhood handles every
competitor, including programs with arbitrary intermediate degrees and
pairs needing different leading normalizers.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem Matched.mono {z : Panel} {a b : ℝ} (h : Matched z a) (he : a ≤ b) : Matched z b := by
  obtain ⟨p,q,hp,hq,hr⟩ := h
  exact ⟨p,q,hp,hq.trans he,hr.trans he⟩

def Detects (w : TrialSpace) (K r : ℝ) :=
  ∀ x ∈ Metric.ball w r, x ∈ jointImage →
  ∀ (P : Prefix) (f g : ℝ[X]) (a b : Coords),
    packed f g ∈ Metric.ball w r → PairAt P f g → P.h ≠ 0 →
    f = assembly P a → g = frame P b →
    primaryAt (panel P a b) (-1) = 0 → primaryAt (panel P a b) 1 = 0 →
    Matched (panel P a b) (K*dist x (packed f g))

theorem pair_neighborhood {P : Prefix} {f g : ℝ[X]} {a b : Coords}
    (h : PairAt P f g) (hh : P.h ≠ 0) (hg : PairGuards f g)
    (ha : f = assembly P a) (hb : g = frame P b) (hr : TwoRoots (panel P a b)) :
    ∃ K > (0:ℝ), ∃ r > (0:ℝ), Detects (packed f g) K r := by
  obtain ⟨L,hl⟩ := retract_exists hh
  obtain ⟨hw,he⟩ := h.read hh
  have hu : IsUnit (compression L P) := by rw [hl];exact isUnit_one
  have hx := h.panel_eq hh hu ha hb
  have hc := hw.panel_smooth (L:=L) (by rwa [he])
  obtain ⟨D,hd,S,hs,ht⟩ := hr.stability
  obtain ⟨M,T,hT,hm⟩ := hc.exists_lipschitzOnWith
  have hf : ∀ᶠ y in 𝓝 (packed f g), readPanel L y ∈ S :=
    hc.continuousAt.tendsto.eventually (by rwa [hx])
  have hU := hw.unit (L:=L) (by rwa [he])
  obtain ⟨r,hp,hq⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hT (hf.and (hU.and (h.local_pair hh hg hl))))
  have hm' : 0 < max 1 (M:ℝ) := lt_max_of_lt_left zero_lt_one
  refine ⟨D * max 1 (M:ℝ),mul_pos hd hm',r,hp,?_⟩
  intro x hx' hj Q p q u v hy hQ hr' hp' hq' h₁ h₂
  obtain ⟨hxt,hxs,_,hi⟩ := hq hx'
  obtain ⟨hyt,hys,hyu,_⟩ := hq hy
  rw [(hQ.read hr').2] at hyu
  have hz := hQ.panel_eq hr' hyu hp' hq'
  rw [← hz] at h₁ h₂ ⊢
  apply (ht _ hxs (hi hj).two_or_low _ hys h₁ h₂).mono
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hm.dist_le_mul _ hxt _ hyt).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)) hd.le

end
end StructureCompetition.SignedGluing
