import KSFinalGapFree

namespace KSFinal
noncomputable section
namespace Gap
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

def indices : Finset Axis := Finset.univ.erase 0

def mass : Actual.O := ∑ i∈indices, (system hd).τ i

def residue : Actual.O := mass hd*mass hd - removed hd B

def mVal (s : Finset Axis) : ℚ :=
  9 - 2 * (s.card:ℚ) - if (0:Axis)∈s then -1 else 1

def cVal (s : Finset Axis) : ℚ :=
  mVal s*mVal s-(64*(if s=∅ ∨ s=indices then 1 else 0)+
    20*(if (0:Axis)∈s then 1 else 0))

theorem mass_val (s : Finset Axis) (x : QMat) (hx : (system hd).signs s x) :
    mass hd x=mVal s • x := by
  have ht := Finset.sum_erase_add (Finset.univ : Finset Axis)
    (fun i => (system hd).τ i x) (Finset.mem_univ 0)
  rw [sum_signs s _ x hx,hx] at ht
  rw [mass,indices,LinearMap.sum_apply,eq_sub_of_add_eq ht,mVal,sub_smul]
  by_cases h : (0:Axis)∈s <;> norm_num [h,Axis] <;> module

theorem residue_val (s : Finset Axis) (x : QMat) (hx : (system hd).signs s x) :
    residue hd B x=cVal s • x := by
  rw [residue,LinearMap.sub_apply,removed,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,shared_action hd B s x hx,Signal.mixed_eq hd,
    (system hd).line_sign 0 s x hx]
  change mass hd (mass hd x)-_=_
  rw [mass_val hd s x hx,map_smul,mass_val hd s x hx,cVal,indices,sub_smul,add_smul,
    mul_smul,mul_smul,mul_smul]
  simp only [ite_smul,one_smul,zero_smul]

theorem indices_iff (s : Finset Axis) : s=indices ↔ s.card=8 ∧ (0:Axis)∉s := by
  constructor
  · rintro rfl
    exact ⟨by decide +kernel,by decide +kernel⟩
  rintro ⟨ha,hb⟩
  apply Finset.eq_of_subset_of_card_le
  · exact fun i hi => Finset.mem_erase.mpr ⟨fun he => hb (he ▸ hi),Finset.mem_univ _⟩
  rw [ha];decide +kernel

theorem table (s : Finset Axis) (hs : s.card%2=0) :
    cVal s*cVal s*cVal s=256*cVal s := by
  have ht : s.card ≤ 9 := Finset.card_le_univ s
  by_cases h : s.card=0
  · rw [Finset.card_eq_zero.mp h]
    norm_num [cVal,mVal]
  have hx : s≠∅ := fun he => h (Finset.card_eq_zero.mpr he)
  have hc : s.card=2 ∨ s.card=4 ∨ s.card=6 ∨ s.card=8 := by omega
  rcases hc with h|h|h|h <;> by_cases hj : (0:Axis)∈s <;>
    norm_num [cVal,mVal,indices_iff,hx,hj,h]

theorem values (s : Finset Axis) :
    ∃ c : ℚ, c*c*c=256*c ∧ ∀ x, (system hd).signs s x → residue hd B x=c • x := by
  by_cases h : s.card%2=0
  · exact ⟨_,table s h,residue_val hd B s⟩
  exact ⟨0,by norm_num,fun x hx => by
    rw [Signal.odd_zero (system hd) χ skew (Signal.system_adj hd)
      (by decide) (by decide) s x hx h,map_zero,smul_zero]⟩

end Gap
end
end KSFinal
