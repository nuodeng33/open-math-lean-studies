import KSFinalSNormal

namespace KSFinal
noncomputable section
namespace Signal
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

def mixed (d : ℚ) : Actual.O := lineMask ((pos d).transpose) d

theorem mixed_eq (hd : d ≠ 0) :
    mixed d=lineMask ((system hd).E 0) ((system hd).ν 0) := rfl

theorem mixed_id (hd : d≠0) : mixed d*mixed d=mixed d := mask_idem (system hd) 0

theorem mixed_test (hd : d≠0) :
    mixed d trial=trial ∧ mixed d (factor*trial)=factor*trial := by
  let F := system hd
  have h : F.signs (fiveᶜ) trial := by
    intro i
    unfold trial
    rw [← steady hd five (by decide +kernel),F.word_sign,
      show Family.label five=fiveᶜ from ite_eq_right (by decide +kernel)]
  have h' : F.τ 0 factor=factor := by
    unfold factor
    rw [← steady hd four (by decide +kernel : four⊆five),F.word_sign,
      show Family.label four=four from ite_eq_left (by decide +kernel),
      ite_eq_right (by decide +kernel : (0:Axis)∉four)]
  have ht : F.τ 0 trial= -trial := (h _).trans (ite_eq_left (by decide +kernel))
  rw [mixed_eq hd,F.line_sign 0 _ trial h,ite_eq_left (by decide +kernel : (0:Axis)∈fiveᶜ),
    F.line_conj,F.τ_mul,h',ht,mul_neg,sub_neg_eq_add,← two_smul ℚ,
    inv_smul_smul₀ (by norm_num : (2:ℚ)≠0)]
  exact ⟨rfl,rfl⟩

theorem mixed_background (hd : d≠0) : mixed d∈background ℝ d := by
  rw [background_eq ℝ hd]
  exact (system hd).line_mem χ skew 0

theorem mixed_comm (hd : d≠0) (M : Actual.O) (h : M∈equivariant (system hd) 0) :
    mixed d*M=M*mixed d :=
  commutes_mask (system hd) χ skew (fun i => (adjoint_fixed χ skew _).mpr (compatible hd i))
    (by decide) (by decide) 0 h

theorem all_equivariant (hd : d≠0) : background ℝ d ≤ equivariant (system hd) 0 := by
  rw [background_eq ℝ hd]
  exact background_equivariant (system hd) χ skew
    (fun i => (adjoint_fixed χ skew _).mpr (compatible hd i)) 0

theorem still_blind (hd : d≠0) (M : Actual.O)
    (hm : mixed d*M=M*mixed d ∧ mixed d*M*mixed d∈background ℝ d) :
    M (factor*trial)=factor*M trial := by
  have hh := (uniform_pair ℝ hd).2.2 _ hm.2
  rw [hm.1,mul_assoc,mixed_id hd] at hh
  change M (mixed d (factor*trial))=factor*M (mixed d trial) at hh
  rw [(mixed_test hd).1,(mixed_test hd).2] at hh
  exact hh

def blind_charge (d : ℚ) (W : Set Actual.O) :=
  ∀ M∈W, mixed d*M*mixed d∈background ℝ d

def general (d : ℚ) (W : Set Actual.O) := circuits (background ℝ d) W

theorem any_cost (hd : d≠0) (W : Set Actual.O)
    (h : ∀ M∈W, M∈equivariant (system hd) 0) (hh : blind_charge d W) :
    ∀ M∈general d W, M (factor*trial)=factor*M trial := by
  have ht := no_gain _ _ (mixed_background hd) (mixed_id hd) W
    (fun M hm => mixed_comm hd M (all_equivariant hd hm))
    (fun M hm => ⟨mixed_comm hd M (h M hm),hh M hm⟩)
  exact fun M hm => still_blind hd M (ht M hm)

end Signal
end
end KSFinal
