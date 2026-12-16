import ParitySingleBarrier
import ParitySingleZeroOn
import ParitySingleTopZero

/-! Additional structural restriction on the active-zero case.
Removing the perpendicular tied input strictly increases the
squared gradient norm. Thus it is the active, not merely one, of
the two exponents that must be nonpositive. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Finset Mixed Filter MeasureTheory
attribute [local irreducible] live

def headVec (t : Site) : Hidden := (1,p t,c t)
def coeff0 (t : Site) : ℝ := weight eps t/2*label t

theorem insert_grad {M : Finset Site} {t : Site} (ht : t ∉ M) :
    gradient0 (insert t M) = gradient0 M + coeff0 t • headVec t := by
  classical
  ext <;> simp [gradient0,headVec,coeff0,sum_insert ht] <;> ring

theorem dot_grad (M : Finset Site) (t : Site) :
    dot (gradient0 M) (headVec t) = normal M t := by
  unfold dot gradient0 headVec normal ip x
  dsimp only
  rw [mul_one,sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem strict_exponent_insert {η : ℝ} {U : Hidden} {M : Finset Site} {t : Site} (he : 0 < η)
    (ht : t ∉ M) (hm : normal (insert t M) t = 0) :
    exponent η U (insert t M) < exponent η U M := by
  have heq := insert_grad ht
  have heq' : gradient0 M = gradient0 (insert t M) - coeff0 t • headVec t :=
    eq_sub_iff_add_eq.mpr heq.symm
  have hs := dot_grad (insert t M) t
  rw [hm] at hs
  have hz : size (gradient0 M) =
      size (gradient0 (insert t M)) + (coeff0 t)^2 * size (headVec t) := by
    rw [heq']
    simp only [size,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    unfold dot at hs
    linear_combination -2*coeff0 t*hs
  have ha : coeff0 t ≠ 0 := by
    unfold coeff0
    have hw := weight_pos input.2.2.1 input.2.2.2.1.le t
    have hlabel := abs_label (i:=t)
    have hne : label t ≠ 0 := by intro hh;rw [hh, abs_zero] at hlabel;norm_num at hlabel
    exact mul_ne_zero (by positivity) hne
  have hsize : 0 < size (headVec t) := by
    simp only [size,headVec,one_pow]
    positivity
  have h := mul_pos (sq_pos_of_ne_zero ha) hsize
  unfold exponent
  rw [hz]
  nlinarith only [mul_pos (sq_pos_of_ne_zero he.ne') h]

theorem active_exponent_nonpos {η : ℝ} {S : State} {U : Hidden}
    (he : 0 < η) (hv : VisibleEnd η S U)
    {t : Site} (ht : g U t = 0) (huniq : ∀ j, j ≠ t → g U j ≠ 0)
    (h : normal (insert t (live L U)) t = 0) :
    exponent η U (insert t (live L U)) ≤ 0 := by
  have ht' : t ∉ live L U := by
    rw [mem_live,ht]
    exact lt_irrefl _
  have hlt := strict_exponent_insert (U:=U) he ht' h
  exact (single_exponent hv ht huniq).elim (fun h0 => hlt.le.trans h0) id

attribute [local instance] netHaar in
theorem active_zero_remaining {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) :
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤ 47/η →
      ∀ t : Site, g U t = 0 → (∀ j, j ≠ t → g U j ≠ 0) →
      normal (insert t (live L U)) t = 0 →
      c t < L ∧ (2-limitQ η U)^2 ≤ 8*η ∧ exponent η U (insert t (live L U)) ≤ 0 := by
  filter_upwards [ae_active_zero_confined he he'] with S hs U hv hE t ht huniq h0
  have hc : c t ≤ L := (encoded t).2.2.1
  have hc0 : c t ≠ L := by
    intro h
    exact visible_top_active_normal_ne_zero hv hE ht huniq h h0
  exact ⟨lt_of_le_of_ne hc hc0,hs U hv hE t ht huniq h0,active_exponent_nonpos he hv ht huniq h0⟩

#print axioms strict_exponent_insert
#print axioms active_zero_remaining
end MAIS.CoinLine.Parity.SingleTail
