module

public import StructureCompetition.BinaryForms.ChebSites

/-! The scaled Chebyshev family has d−1 marked extrema before the stationary endpoint, including scale one. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d j : ℕ} {a b s : ℝ}

theorem cheb_site_value (hd : 3≤d) (hb : cos (step d)<b)
    (hj : j∈Finset.Ico 1 d) (s : ℝ) :
    traceForm d (cheb d b s) (chebSite d b s j)=(-1:ℝ)^j := by
  have hi := internal_cos hj hb
  have he : b*cos (chebSite d b s j-s)=cos (j*step d) := by
    rw [chebSite,sub_right_comm,sub_self,zero_sub,cos_neg,cos_arccos hi.1.le hi.2.le,
      mul_div_cancel₀ _ ((cos_step_pos hd).trans hb).ne']
  rw [cheb_cos _ _ _ _ _ he,mul_left_comm,turns (by omega : 0<d),cos_nat_mul_pi]

theorem cheb_card (hd : 3≤d) (hb : cos (step d)<b) (s : ℝ) :
    (chebSites d b s).card+1=d := by
  rw [chebSites,Finset.card_image_of_injOn (cheb_order hd hb s).injOn,Nat.card_Ico]
  omega

theorem cheb_last (hd : 3≤d) (hb : cos (step d)<b)
    (hs : (chebSites d b s).Nonempty) :
    traceForm d (cheb d b s) ((chebSites d b s).max' hs)= -1 := by
  have hv : 1∈Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  have he : (chebSites d b s).max' hs=chebSite d b s 1 := by
    apply le_antisymm _ ((chebSites d b s).le_max' _ (Finset.mem_image_of_mem _ hv))
    obtain ⟨j,hj,hg⟩ := Finset.mem_image.mp ((chebSites d b s).max'_mem hs)
    exact hg.symm.trans_le ((cheb_order hd hb s).antitoneOn hv hj (Finset.mem_Ico.mp hj).1)
  rw [he,cheb_site_value hd hb hv,pow_one]

theorem cheb_chain (hd : 3≤d) (hb : cos (step d)<b) (hu : b≤1)
    (ha : |a|=1) (s : ℝ) : ArcChain d (a • cheb d b s) (s-π) (chebSites d b s) := by
  have hv : |b|≤1 := (abs_of_pos ((cos_step_pos hd).trans hb)).trans_le hu
  have hp := (cheb_form d b s).scale a
  have hf : Feasible d (a • cheb d b s) := by
    rw [Feasible,spectral_scale,ha,one_mul]
    exact cheb_feasible d hv _
  have hn : Nonconstant d (a • cheb d b s) := by
    refine ⟨chebSite d b s 1,chebSite d b s 2,?_⟩
    have h₁ : 1∈Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
    have h₂ : 2∈Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨by omega,hd⟩
    rw [trace_scale,trace_scale,cheb_site_value hd hb h₁,cheb_site_value hd hb h₂]
    intro he
    have hn := mul_left_cancel₀ (abs_ne_zero.mp (ha.trans_ne one_ne_zero)) he
    norm_num at hn
  refine chain_of_contacts hp hf hn ?_ ?_ ?_ (cheb_card hd hb s)
  · rw [sub_add_cancel]
    have hg := (trace_derivative (cheb_form d b s) s).const_mul a
    rw [cheb_stationary d hv,mul_zero] at hg
    have he : traceForm d (a • cheb d b s)=fun x => a*traceForm d (cheb d b s) x :=
      funext (trace_scale _ _ _)
    exact (trace_derivative hp s).deriv.symm.trans (by rw [he];exact hg.deriv)
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    rw [sub_add_cancel]
    exact cheb_position hb hj s
  intro t ht
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
  rw [Active,trace_scale,cheb_site_value hd hb hj,abs_mul,ha,abs_pow,abs_neg,abs_one,one_pow,one_mul]

end
end StructureCompetition.BinaryForms
