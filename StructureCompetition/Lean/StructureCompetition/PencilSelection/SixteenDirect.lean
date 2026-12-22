module

public import StructureCompetition.PencilSelection.SixteenModel

/-!
# Represent every direct high readout over the common sixteen

PAIR-OBSTRUCTION.md §2. In the repeated 16+8 case the difference
may have a quartic multiplier with arbitrary lower coefficients.
The residual terms still have degree at most 16 and row 15 zero.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def overSixteen (U : Reg) (S : ℝ[X]) :=
  U.map (LinearMap.mulLeft ℝ S) ⊔ alignedRows 4 0

variable {U V : Reg} {H S p q f g : ℝ[X]}

theorem SixteenModel.lower (h : SixteenModel U V H S) : U ≤ alignedRows 2 0 := by
  rw [h.old]
  exact augment_le (aligned_lower (program_degree program_early) (by decide)) h.octic.1

theorem SixteenModel.upper (h : SixteenModel U V H S) : V ≤ alignedRows 4 0 := by
  rw [h.peak]
  exact augment_le (h.lower.trans (aligned_mono (by decide))) h.top.1

theorem SixteenModel.decompose (h : SixteenModel U V H S) (hp : p ∈ V) :
    ∃ a ∈ U, ∃ c : ℝ, p = a+C c*S := by
  rw [h.peak] at hp
  obtain ⟨a,ha,c,he⟩ := mem_augment.mp hp
  exact ⟨a,ha,c,by rwa [← smul_eq_C_mul,eq_comm]⟩

theorem SixteenModel.low_factor (h : SixteenModel U V H S)
    (hp : p ∈ V) (hq : q ∈ U) : p*q ∈ overSixteen U S := by
  obtain ⟨a,ha,c,rfl⟩ := h.decompose hp
  have ht : S*(C c*q) ∈ U.map (LinearMap.mulLeft ℝ S) :=
    Submodule.mem_map.mpr ⟨_,mul_C_mem c hq,rfl⟩
  have hv : a*q ∈ alignedRows 4 0 :=
    aligned_mul (i := 2) (j := 2) (by decide) (by decide) (h.lower ha) (h.lower hq)
  rw [add_mul,mul_comm (C c) S,mul_assoc S]
  exact (overSixteen U S).add_mem (mem_sup_right hv) (mem_sup_left ht)

theorem SixteenModel.product (h : SixteenModel U V H S)
    (hp : p ∈ V) (hq : q ∈ V) (hu : (p*q).natDegree ≤ 24) :
    p*q ∈ overSixteen U S := by
  have hh : bounded U 8 := fun _ hx => (aligned_iff.mp (h.lower hx)).1
  have ht : S.natDegree = 16 := h.top.degree
  have hd : 8 < S.natDegree := by omega
  have hd' := h.peak
  have hp' := high_augment hh hd (show p ∈ augment U S from hd' ▸ hp)
  have hq' := high_augment hh hd (show q ∈ augment U S from hd' ▸ hq)
  rcases hq' with hq'|hq'
  · exact h.low_factor hp hq'
  rcases hp' with hp'|hp'
  · rw [mul_comm p q]
    exact h.low_factor hq hp'
  have hn : p ≠ 0 := by intro e;rw [e,natDegree_zero] at hp';omega
  have hm : q ≠ 0 := by intro e;rw [e,natDegree_zero] at hq';omega
  rw [natDegree_mul hn hm,hp',hq',ht] at hu
  omega

theorem SixPair.over {A : SixPair V} (h : SixteenModel U V H S) (hd : A.direct) :
    A.output ≤ overSixteen U S :=
  pair_span_le (h.upper.trans le_sup_right) (h.product A.a A.b A.cap5)
    (h.product hd.1 hd.2 A.cap6)

theorem over_decompose (hp : p ∈ overSixteen U S) :
    ∃ a ∈ U, p-S*a ∈ alignedRows 4 0 := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hx
  exact ⟨a,ha,by simpa using hy⟩

theorem multiplier_low (hs : MonicBlock 4 S) (hg : g.natDegree ≤ 20)
    (hb : g-S*q ∈ alignedRows 4 0) : q.natDegree ≤ 4 := by
  have hh : (S*q).natDegree ≤ 20 := by
    have ht := (aligned_iff.mp hb).1
    have hk := natDegree_sub_le g (g-S*q)
    rw [sub_sub_cancel] at hk
    exact hk.trans (max_le hg (ht.trans (by decide)))
  by_cases hn : q = 0
  · simp [hn]
  rw [natDegree_mul hs.monic.ne_zero hn,hs.degree] at hh
  omega

theorem SixteenModel.direct_pair (h : SixteenModel U V H S)
    (hf : f ∈ overSixteen U S) (hg : g ∈ overSixteen U S) (hs : StandardPair f g) :
    ∃ R Q, MonicBlock 2 R ∧ R-H ∈ early ∧ MonicBlock 1 Q ∧
      f-S*R ∈ alignedRows 4 0 ∧ g-S*Q ∈ alignedRows 4 0 := by
  obtain ⟨R,hR,h₁⟩ := over_decompose hf
  obtain ⟨Q,hQ,h₂⟩ := over_decompose hg
  have hq := multiplier_low h.top hs.deg2.le h₂
  have hu := (aligned_iff.mp (h.lower hR)).1
  have h₈ : R.coeff 8 = 1 := by
    have hz := aligned_remainder h₁ (Or.inr (by decide : 16 < 24))
    rw [coeff_sub,hs.topF,show 24=16+8 from rfl,
      coeff_mul_add_eq_of_natDegree_le h.top.degree.le hu,h.top.2,one_mul] at hz
    exact (sub_eq_zero.mp hz).symm
  have h₄ : Q.coeff 4 = 1 := by
    have hz := aligned_remainder h₂ (Or.inr (by decide : 16 < 20))
    rw [coeff_sub,hs.topG,show 20=16+4 from rfl,
      coeff_mul_add_eq_of_natDegree_le h.top.degree.le hq,h.top.2,one_mul] at hz
    exact (sub_eq_zero.mp hz).symm
  have hH : H ∈ U := by rw [h.old]; exact new_mem _ _
  have hm : H.natDegree = 8 := h.octic.degree
  have drop {p : ℝ[X]} (hp : p ∈ U) (hn : p.natDegree ≠ 8) : p ∈ early := by
    rw [h.old] at hp
    exact (high_augment (program_degree program_early)
      (show 2^2 < H.natDegree by omega) hp).resolve_right (by omega)
  refine ⟨R,Q,⟨h.lower hR,h₈⟩,drop (U.sub_mem hR hH) ?_,⟨?_,h₄⟩,h₁,h₂⟩
  · intro e
    have hn : R-H ≠ 0 := by intro hz; simp [hz] at e
    have hv : H.coeff 8 = 1 := h.octic.2
    apply leadingCoeff_ne_zero.mpr hn
    rw [← coeff_natDegree,e,coeff_sub,h₈,hv,sub_self]
  rw [aligned_one]
  exact drop hQ (by omega)

end
end StructureCompetition.PencilSelection
