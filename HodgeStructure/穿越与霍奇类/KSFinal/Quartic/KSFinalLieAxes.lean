import KSFinalLieSplit

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


theorem undo_scale (R : Submodule ℚ QMat) (x : QMat) (a : ℚ) (ha : a ≠ 0)
    (h : a • x∈R) : x∈R := by
  simpa only [inv_smul_smul₀ ha] using R.smul_mem a⁻¹ h

theorem solve_pair (R : Submodule ℚ QMat) (x y : QMat) (a b r : ℚ)
    (hd : a^2*r-b^2 ≠ 0)
    (hs : a • x + b • y ∈ R) (hf : b • x + (a*r) • y∈R) :
    x∈R ∧ y∈R := by
  constructor
  · apply undo_scale R x _ hd
    rw [show (a^2*r-b^2) • x = (a*r) • (a • x+b • y) - b • (b • x+(a*r) • y) by module]
    exact R.sub_mem (R.smul_mem _ hs) (R.smul_mem _ hf)
  · apply undo_scale R y _ hd
    rw [show (a^2*r-b^2) • y = a • (b • x+(a*r) • y)-b • (a • x+b • y) by module]
    exact R.sub_mem (R.smul_mem _ hf) (R.smul_mem _ hs)

def leftAxis (d : ℚ) (i : Fin 3) := U d i * posB d
def rightAxis (d : ℚ) (i : Fin 3) := posA d * V d i

theorem left_sq (d : ℚ) (i : Fin 3) :
    leftAxis d i * leftAxis d i = weight3 d i • (1:QMat) := by
  obtain ⟨_,h1,h2,_⟩ := sample_weights d i
  have h3 := (sample_orthogonal i).2.2.1
  rw [leftAxis,U,posB,snd_equal _ _ _ _ (eV_square _ _) (eV_anti _ _ _ h3),
    eV_square,h1,h2,smul_smul,neg_mul_neg,one_mul]

theorem axes_mixed (p : Parameters d) (i : Fin 3) :
    block p i.succ * block p 0 * moving p i =
      (-(mass p i.succ * mass p 0)) •
        ((p.a*p.e) • leftAxis d i + (p.b*p.c*weight3 d i) • rightAxis d i) := by
  obtain ⟨ha,hb,hu,hv⟩ := sample_weights d i
  obtain ⟨hpu,hpv,hqu,hqv,huv⟩ := sample_orthogonal i
  have hxy : leftAxis d i * rightAxis d i = rightAxis d i * leftAxis d i :=
    TwoPairs.disjoint _ _ _ _ (eV_anti d _ _ hpu.symm) (eV_anti d _ _ huv)
      (eV_anti d 2 1 (by decide)) (eV_anti d _ _ hqv)
  have hy : rightAxis d i * rightAxis d i = 1 := by
    rw [rightAxis,posA,V,fst_equal _ _ _ _ (eV_square _ _) (eV_anti _ _ _ hpv),
      eV_square,ha,hv,smul_smul,neg_mul_neg,one_mul,one_smul]
  have hprod : col d i.succ i.succ * col d 0 0 = -(leftAxis d i*rightAxis d i) := by
    rw [col_diagonal]
    have hA : eV d 1 * eV d 1 = 1 := by rw [eV_square,ha,one_smul]
    have hB : eV d 2 * eV d 2 = 1 := by rw [eV_square,hb,one_smul]
    have hM : P d * (leftAxis d i * rightAxis d i) = U d i * V d i := by
      rw [P,leftAxis,rightAxis,posA,posB,U,V,← mul_assoc,
        TwoPairs.common_right _ _ _ hB (eV_anti _ _ _ hqu),neg_mul,
        TwoPairs.common_left _ _ _ hA (eV_anti _ _ _ hpu),neg_neg]
    change P d * (U d i * V d i) = _
    rw [← hM,← mul_assoc,P_sq,neg_mul,one_mul]
  have hh : moving p i = (p.b*p.c) • leftAxis d i + (p.a*p.e) • rightAxis d i := rfl
  rw [block,block,smul_mul_assoc,mul_smul_comm,hprod,smul_smul,smul_neg,neg_mul,
    smul_mul_assoc,neg_smul,hh,mul_add,mul_smul_comm,mul_smul_comm]
  rw [mul_assoc _ _ (rightAxis d i),hy,mul_one,
     hxy, mul_assoc, left_sq, mul_smul_comm,mul_one]
  module

variable (hd : 0<d) (p : Parameters d) (R : Submodule ℚ QMat)
    (hr : closed R) (hc : containsParts p R)
include hd hr hc

theorem axis_members (i : Fin 3) : leftAxis d i ∈R ∧ rightAxis d i ∈R := by
  have hh := all_high hd p R hr hc i
  have hz : fAd p (moving p i) ∈ R :=
    R.smul_mem _ (hr _ hc.1 _ (hr _ hc.1 _ hh))
  have h := R.sub_mem hz (R.smul_mem (mean p i.succ 0) hh)
  change Frequency.offset (fAd p) (mean p i.succ 0) (moving p i) ∈ R at h
  have eq : Frequency.offset (fAd p) (mean p i.succ 0) (moving p i) =
      (-2:ℚ) • (block p i.succ*block p 0*moving p i) :=
    (mixed_frequencies p i.succ 0 (Fin.succ_ne_zero _) (p.b*p.c) (p.a*p.e)).1
  rw [eq,axes_mixed] at h
  exact solve_pair R _ _ _ _ _
    (p.separated (weight3 d i) (by unfold weight3;split <;> simp)) hh
    (undo_scale R _ _ (neg_ne_zero.mpr (mul_ne_zero (mass_ne p i.succ) (mass_ne p 0)))
      (undo_scale R _ _ (by norm_num : (-2:ℚ) ≠ 0) h))

end Quartic
end
end KSFinal
