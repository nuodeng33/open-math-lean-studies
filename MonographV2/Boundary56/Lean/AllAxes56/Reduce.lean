module

public import AllAxes56.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Transfer the signed boxes to arbitrary fixed lower coefficients.
No continuous choice of a root is used.  The modulus of every chosen
root tends to zero, which gives the same neighborhood for both signs. -/
@[expose] public section
namespace AllAxes56
open Polynomial MultiplicationBudget Filter Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def AxisTable : Prop :=
  ∀ j : ℕ, 6 ≤ j → j ≤ 54 → AxisBox j 1 ∧ (Even j → AxisBox j (-1))

lemma choose_scale (table : AxisTable) {j : ℕ} (hj : 6 ≤ j) (h54 : j ≤ 54)
    {r : ℝ} (hr : r ≠ 0) :
    ∃ (s : Int) (u : ℝ), AxisBox j s ∧ |(s:ℝ)| = 1 ∧ u^(56-j) = (s:ℝ)*r := by
  let w := 56-j
  let v := |r| ^ ((w:ℝ)⁻¹)
  have hv : v^w = |r| :=
    Real.rpow_inv_natCast_pow (abs_nonneg _) (show w ≠ 0 by unfold w; omega)
  obtain ⟨p,n⟩ := table j hj h54
  rcases lt_or_gt_of_ne hr with h|h
  · rw [abs_of_neg h] at hv
    by_cases he : Even j
    · exact ⟨-1,v,n he,by norm_num,by simpa [w] using hv⟩
    · have ho : Odd (56-j) := by
        rw [Nat.even_iff] at he
        rw [Nat.odd_iff]
        omega
      refine ⟨1,-v,p,by norm_num,?_⟩
      rw [ho.neg_pow, show v^(56-j) = -r from hv]
      simp
  · rw [abs_of_pos h] at hv
    exact ⟨1,v,p,by norm_num,by simpa [w] using hv⟩

def scaledRows (P : ℝ[X]) (ε u : ℝ) (i : Fin 55) :=
  P.coeff i.val / ε * u^(56-i.val)

theorem recover (P : ℝ[X]) (hP : P.natDegree ≤ 54) {ε u : ℝ}
    (he : ε ≠ 0) (hu : u ≠ 0) {j : ℕ} {s : Int} (hbox : AxisBox j s)
    (h : ∀ i, |scaledRows P ε u i - (if i.val = j then (s:ℝ) else 0)| ≤ readoutRadius) :
    Computes (inputs ℝ) 8 (P + C ε * X^56) := by
  obtain ⟨q,hq,hd,h56,h55,rows⟩ := hbox _ h
  have prog := (hq.rescaleInput u).scaleOutput (ε/u^56)
  rw [smul_eq_C_mul] at prog
  have eq : C (ε/u^56) * q.comp (C u * X) = P + C ε * X^56 := by
    ext i
    rw [coeff_C_mul,comp_C_mul_X_coeff,coeff_add,coeff_C_mul,coeff_X_pow]
    by_cases hi : i < 55
    · have row : q.coeff i = P.coeff i / ε * u^(56-i) := rows ⟨i,hi⟩
      rw [row,ite_eq_right (show i ≠ 56 by omega),mul_zero,add_zero,
          mul_assoc (P.coeff i / ε),←pow_add,show 56-i+i = 56 by omega]
      field_simp
    · rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by omega),zero_add]
      rcases (show i = 55 ∨ i = 56 ∨ 56 < i by omega) with rfl|rfl|hgt
      · simp [h55]
      · rw [h56,ite_eq_left rfl,mul_one,one_mul]
        exact div_mul_cancel₀ _ (pow_ne_zero _ hu)
      · rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega),
          ite_eq_right (show i ≠ 56 by omega),zero_mul,mul_zero,mul_zero]
  exact eq ▸ prog

lemma small_lower (P : ℝ[X]) (a : ℝ) (j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| < δ → ∀ i : Fin 55, i.val < j →
      |P.coeff i.val/a * u^(j-i.val)| ≤ readoutRadius := by
  have hd : ∀ᶠ u : ℝ in 𝓝 0, ∀ i : Fin 55, i.val < j →
      |P.coeff i.val/a * u^(j-i.val)| ≤ readoutRadius := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i.val < j
    · have hc : Continuous (fun u : ℝ => |P.coeff i.val/a * u^(j-i.val)|) := by fun_prop
      have h0 : |P.coeff i.val/a * (0:ℝ)^(j-i.val)| < readoutRadius := by
        rw [zero_pow (by omega : j-i.val ≠ 0),mul_zero,abs_zero]
        norm_num [readoutRadius]
      exact ((hc.tendsto 0).eventually (gt_mem_nhds h0)).mono fun _ h _ => le_of_lt h
    · exact Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hd
  refine ⟨δ,hδ,fun u hu => hs ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact hu

theorem middle (table : AxisTable) (P : ℝ[X]) (hj : 6 ≤ P.natDegree)
    (h54 : P.natDegree ≤ 54) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0, Computes (inputs ℝ) 8 (P + C ε * X^56) := by
  let j := P.natDegree
  let a := P.coeff j
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro hz
    rw [hz,natDegree_zero] at hj
    omega)
  obtain ⟨δ,hδ,hs⟩ := small_lower P a j
  have hc : Continuous (fun ε : ℝ => |ε/a|) := by fun_prop
  have h0 : |(0:ℝ)/a| < δ^(56-j) := by rw [zero_div,abs_zero]; positivity
  have hsmall : ∀ᶠ ε : ℝ in 𝓝 0, |ε/a| < δ^(56-j) :=
    (hc.tendsto 0).eventually (gt_mem_nhds h0)
  have hn : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,hn] with ε hε he
  obtain ⟨s,u,hbox,habs,hu⟩ := choose_scale table hj h54 (div_ne_zero he ha)
  have hsn : (s:ℝ) ≠ 0 := abs_pos.mp (by rw [habs]; exact one_pos)
  have hnz : u ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : 56-P.natDegree ≠ 0)] at hu
    exact (mul_ne_zero hsn (div_ne_zero he ha)) hu.symm
  have hlt : |u| < δ := by
    by_contra! h
    have h' := pow_le_pow_left₀ hδ.le h (56-P.natDegree)
    rw [←abs_pow,hu,abs_mul,habs,one_mul] at h'
    exact hε.not_ge h'
  refine recover P h54 he hnz hbox (fun i => ?_)
  unfold scaledRows
  change |P.coeff i.val/ε * u^(56-i.val) - (if i.val = j then (s:ℝ) else 0)| ≤ _
  rcases lt_trichotomy i.val j with hi|hi|hi
  · rw [ite_eq_right hi.ne,sub_zero,show 56-i.val = 56-j+(j-i.val) by
        unfold j at *; omega,pow_add,show u^(56-j) = (s:ℝ)*(ε/a) from hu]
    rw [show P.coeff i.val/ε * ((s:ℝ)*(ε/a)*u^(j-i.val)) =
        (s:ℝ)*(P.coeff i.val/a*u^(j-i.val)) by field_simp,
      abs_mul,habs,one_mul]
    exact hs u hlt i hi
  · rw [ite_eq_left hi,hi,show u^(56-j) = (s:ℝ)*(ε/a) from hu]
    change |a/ε * ((s:ℝ)*(ε/a)) - (s:ℝ)| ≤ _
    rw [show a/ε * ((s:ℝ)*(ε/a)) = (s:ℝ) by field_simp,sub_self,abs_zero]
    norm_num [readoutRadius]
  · rw [ite_eq_right hi.ne',sub_zero,coeff_eq_zero_of_natDegree_lt hi,
      zero_div,zero_mul,abs_zero]
    norm_num [readoutRadius]

#print axioms middle
end
end AllAxes56
