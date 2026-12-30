import KSFinalYObservable

namespace KSFinal
noncomputable section
namespace Layer
open Criterion
open Forms

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
    (F : FamilyData K d)

open KSClifford.System



abbrev standard := fibre ℝ

theorem skew_derivative {X Y : KSFull.Axis → ℝ} (h : standard.dot X Y = 0)
    (i j k l : Index) :
    (∑ r, (standard.ν r)⁻¹ *
       (D₂ (standard.rotation X Y) (standard.P r) i j * standard.P r k l)) =
       2 * standard.plane X i j * standard.plane Y k l -
       2 * standard.plane Y i j * standard.plane X k l := by
  have hh (r : KSFull.Axis) :
      (standard.ν r)⁻¹ * (D₂ (standard.rotation X Y) (standard.P r) i j * standard.P r k l) =
        2 * standard.plane X i j * (Y r * standard.P r k l) -
        2 * standard.plane Y i j * (X r * standard.P r k l) := by
    rw [standard.dLetter h r,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul]
    have hn := standard.nz r
    field_simp
  simp only [hh,Finset.sum_sub_distrib,← Finset.mul_sum]
  have ha (z : KSFull.Axis → ℝ) :
      ∑ r, z r * standard.P r k l = standard.plane z k l := by
    rw [standard.plane_apply]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [ha,ha]

theorem pair_derivative {X Y : KSFull.Axis → ℝ} (h : standard.dot X Y = 0)
    (i j k l : Index) :
    (∑ r, (standard.ν r)⁻¹ * delta (standard.rotation X Y)
      (join₂ (standard.P r) (standard.P r)) i j k l) = 0 := by
  simp only [join₂_delta,mul_add,Finset.sum_add_distrib]
  have ht (r : KSFull.Axis) :
      standard.P r i j * D₂ (standard.rotation X Y) (standard.P r) k l =
      D₂ (standard.rotation X Y) (standard.P r) k l * standard.P r i j := mul_comm _ _
  simp only [ht,skew_derivative h]
  ring

theorem omega_derivative {X Y : KSFull.Axis → ℝ} (h : standard.dot X Y = 0) :
    invariant₄ (standard.rotation X Y) observedQ := by
  rw [inv_iff]
  intro i j k l
  have he : (fun a b c e => (observedQ a b c e:ℝ)) =
      fun a b c e => ∑ r, (standard.ν r)⁻¹ * KSClifford.sq4 (standard.P r) a b c e :=
    funext fun a => funext fun b => funext fun c => funext fun e => real_observed _ _ _ _
  rw [he,delta_sum _ (fun r => KSClifford.sq4 (standard.P r))]
  simp only [square_delta,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    pair_derivative h,sub_zero,add_zero]

theorem chi_derivative {X Y : KSFull.Axis → ℝ} (h : standard.dot X Y = 0)
    (i j k l : Index) :
    delta (standard.rotation X Y) (KSClifford.sq4 standard.χ) i j k l = 0 := by
  rw [square_delta]
  simp only [join₂_delta,standard.dChi h,Matrix.zero_apply,zero_mul,mul_zero,add_zero,sub_zero]

theorem omega_passes : passes F observedQ := by
  refine ⟨observed_alt,fun i => ?_⟩
  have h := F.orthogonal i
  rw [← isometryV] at h
  exact omega_derivative h

theorem raw_passes : passes F (zL ℚ) := by
  constructor
  · change zL ℚ∈Criterion.alternating KSFull.C
    rw [raw_entry]
    have hs : Alt (Forms.halfWedge actual.χ) := by
      have h := actual.skew
      refine ⟨?_,?_,?_,?_⟩ <;> intro i j k l <;> simp only [Forms.halfWedge]
      · rw [Forms.flip h j i];ring
      · rw [Forms.flip h l k];ring
      · rw [Forms.flip h k i,Forms.flip h l j,Forms.flip h k j,Forms.flip h l i];ring
      · rw [Forms.flip h k j];ring
    exact (Criterion.alternating KSFull.C).add_mem
      ((Criterion.alternating KSFull.C).smul_mem _ observed_alt)
      ((Criterion.alternating KSFull.C).smul_mem _ hs)
  intro i
  have h := F.orthogonal i
  rw [← isometryV] at h
  rw [inv_iff]
  intro a b c e
  have hw := (inv_iff _ _).mp (omega_derivative h) a b c e
  have he : (fun a b c e => (zL ℚ a b c e:ℝ)) = zL ℝ :=
    funext fun a => funext fun b => funext fun c => funext fun e => real_entry a b c e
  have ho : standard.omega = fun a b c e => (observedQ a b c e:ℝ) :=
    funext fun a => funext fun b => funext fun c => funext fun e => (real_observed a b c e).symm
  change delta (standard.rotation _ _) _ a b c e = 0
  rw [he,overField,← show standard= fibre ℝ from rfl,ho,sum4,hw,chi_derivative h]
  ring

end Layer
end
end KSFinal
