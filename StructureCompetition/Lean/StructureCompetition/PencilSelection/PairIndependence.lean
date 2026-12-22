module

public import StructureCompetition.PencilSelection.PairLimit

/-!
# An arbitrary independent pair reduces to two shifted monic targets

PAIR-OBSTRUCTION.md §1. Independence is taken modulo the old
space. The two shifts in this reduction are fixed polynomials,
not a choice of a new weak solution for the target.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def IndependentMod (V : Reg) (f g : ℝ[X]) : Prop :=
  ∀ a b : ℝ, mixPair a b f g ∈ V → a = 0 ∧ b = 0

variable {P : Prefix} {F G f g v w : ℝ[X]} {V : Reg}

theorem independent_minor {u v : ℝ[X]} {a b c d : ℝ} (hu : u ∈ V) (hv : v ∈ V)
    (h : IndependentMod V (u+C a*F+C b*G) (v+C c*F+C d*G)) : a*d-b*c ≠ 0 := by
  intro he
  have hδ : C a*C d - C b*C c = (0:ℝ[X]) := by rw [← map_mul,← map_mul,← map_sub,he,map_zero]
  have h₁ := h d (-b) (by
    convert V.sub_mem (mul_C_mem d hu) (mul_C_mem b hv) using 1
    rw [mixPair,map_neg]
    linear_combination F*hδ)
  have h₂ := h (-c) a (by
    convert V.sub_mem (mul_C_mem a hv) (mul_C_mem c hu) using 1
    rw [mixPair,map_neg]
    linear_combination G*hδ)
  have hb := neg_eq_zero.mp h₁.2
  have ha := h₂.2
  apply one_ne_zero (h 1 0 ?_).1
  simpa only [mixPair,ha,hb,map_zero,map_one,zero_mul,one_mul,add_zero] using hu

theorem StandardPair.minor (h : StandardPair F G) : headMinor F G = 1 := by
  have hf : F.coeff 24 = 1 := h.deg1 ▸ h.first.coeff_natDegree
  have hg : G.coeff 20 = 1 := h.deg2 ▸ h.second.coeff_natDegree
  rw [headMinor,hf,hg,coeff_eq_zero_of_natDegree_lt (h.deg2.trans_lt (by decide : 20 < 24))]
  ring

theorem IndependentMod.head (h : IndependentMod P.V f g) (hs : StandardPair F G)
    (hf : f ∈ P.plane F G) (hg : g ∈ P.plane F G) : headMinor f g ≠ 0 := by
  obtain ⟨a,b,u,hu,rfl⟩ := (mem_plane P).mp hf
  obtain ⟨c,d,v,hv,rfl⟩ := (mem_plane P).mp hg
  rw [pair_minor (bounded_mono (bounded_V P) (by decide)) hu hv,hs.minor,mul_one]
  exact independent_minor hu hv h

theorem IndependentMod.normalize (h : IndependentMod P.V f g) (hs : StandardPair F G)
    (hf : f ∈ P.plane F G) (hg : g ∈ P.plane F G) (hl : JointLimit f g) :
    ∃ v ∈ P.V, ∃ w ∈ P.V, JointLimit (F+v) (G+w) := by
  have hn : headMinor g f ≠ 0 := by
    rw [show headMinor g f = -headMinor f g by unfold headMinor;ring]
    exact neg_ne_zero.mpr (h.head hs hf hg)
  have he := (pair_change (bounded_mono (bounded_V P) (by decide)) hg hf hn).2
  have hm : F ∈ pairSpan P.V g f := he ▸ (show F ∈ pairSpan P.V G F from plane_left P F G)
  have hm' : G ∈ pairSpan P.V g f := he ▸ (show G ∈ pairSpan P.V G F from plane_right P F G)
  obtain ⟨a,b,u,hu,h₁⟩ := pair_decompose hm
  obtain ⟨c,d,v,hv,h₂⟩ := pair_decompose hm'
  refine ⟨-u,P.V.neg_mem hu,-v,P.V.neg_mem hv,?_⟩
  rw [show F+-u = mixPair b a f g by rw [h₁,mixPair];ring,
    show G+-v = mixPair d c f g by rw [h₂,mixPair];ring]
  exact hl.mix b a d c

theorem StandardPair.old (h : StandardPair F G) (hv : v ∈ P.V) (hw : w ∈ P.V) :
    StandardPair (F+v) (G+w) := by
  have ha := (bounded_V P _ hv).trans_lt (show 12 < F.natDegree by rw [h.deg1];decide)
  have hb := (bounded_V P _ hw).trans_lt (show 12 < G.natDegree by rw [h.deg2];decide)
  exact ⟨h.first.add_of_left (degree_lt_degree ha),
    (natDegree_add_eq_left_of_natDegree_lt ha).trans h.deg1,
    h.second.add_of_left (degree_lt_degree hb),
    (natDegree_add_eq_left_of_natDegree_lt hb).trans h.deg2⟩

theorem positive_pair_of_shifts (hs : StandardPair F G)
    (h : ∀ v ∈ P.V, ∀ w ∈ P.V, ¬ JointLimit (F+v) (G+w))
    (hf : f ∈ P.plane F G) (hg : g ∈ P.plane F G) (hi : IndependentMod P.V f g) :
    0 < rho24 f g := by
  have hb : bounded (P.plane F G) 24 :=
    bounded_augment (bounded_augment (bounded_mono (bounded_V P) (by decide))
      (hs.deg2.trans_le (by decide))) hs.deg1.le
  apply lt_of_le_of_ne Metric.infDist_nonneg
  intro hz
  have hl := (rho24_zero_iff (hb _ hf) (hb _ hg)).mp hz.symm
  obtain ⟨v,hv,w,hw,he⟩ := hi.normalize hs hf hg hl
  exact h v hv w hw he

end
end StructureCompetition.PencilSelection
