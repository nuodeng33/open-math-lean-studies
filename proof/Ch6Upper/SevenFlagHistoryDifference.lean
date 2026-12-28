module
public import Ch6Upper.SevenFlagHistoryHelper
public import Ch6Upper.SevenFlagPhysical45

@[expose] public section
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

/-- The eliminated 24th coefficient fixes the old B1 coefficient to one.
The original sixth-gate residual degree is therefore also the degree of
the actual, unscaled difference B2-B1, not of an unrelated proxy. -/
theorem actual_flag_difference_degree {W : Space ℝ} {B1 B2 v : ℝ[X]}
    (hW : ∀ p∈W,p.natDegree≤12) (hB1 : B1.Monic) (hB2 : B2.Monic)
    (h1 : B1.natDegree=24) (h2 : B2.natDegree=24)
    (hv : v∈adjoin W B1) (hd : (B2-v).natDegree=20) :
    (B2-B1).natDegree=20 ∧ (B2-B1).coeff 20≠0 := by
  obtain ⟨w,hw,a,he⟩ := split_mem hv
  have hwdeg := hW w hw
  have hw24 : w.coeff 24=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hB1c : B1.coeff 24=1 := by rw [←h1,hB1.coeff_natDegree]
  have hB2c : B2.coeff 24=1 := by rw [←h2,hB2.coeff_natDegree]
  have hres24 : (B2-v).coeff 24=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [he,smul_eq_C_mul,coeff_sub,coeff_add,coeff_C_mul,hw24,hB1c,hB2c] at hres24
  have ha : a=1 := by linarith
  have hve : v=w+B1 := by rw [he,ha,one_smul]
  have hrel : B2-B1=(B2-v)+w := by rw [hve]; ring
  have hdeg : (B2-B1).natDegree=20 := by
    rw [hrel,natDegree_add_eq_left_of_natDegree_lt (by omega),hd]
  refine ⟨hdeg,?_⟩
  rw [←hdeg]
  rw [coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (by intro hn; rw [hn,natDegree_zero] at hdeg; omega)

theorem flag_adjoin_swap (W : Space ℝ) (A B : ℝ[X]) :
    adjoin (adjoin W A) B = adjoin (adjoin W B) A := by
  unfold adjoin
  ac_rfl

/-- The original sixth register is the span of W, B1 and D=B2-B1.
No assumption about the reduced canonical row is needed. -/
theorem flag_adjoin_difference (W : Space ℝ) (B1 B2 : ℝ[X]) :
    adjoin (adjoin W B1) B2 = adjoin (adjoin W (B2-B1)) B1 := by
  rw [adjoin_sub B2 (new_mem W B1),flag_adjoin_swap]

/-- The actual degree-twenty monic last input has its forced nonzero
D coefficient; the other term belongs to the original lower span. -/
theorem actual_flag_final_low {W : Space ℝ} {D B1 g : ℝ[X]}
    (hW : ∀ p∈W,p.natDegree≤12)
    (hd : D.natDegree=20) (hb : B1.natDegree=24)
    (hg : g∈adjoin (adjoin W D) B1) (hgd : g.natDegree=20) :
    ∃ J∈W, ∃ β : ℝ, β≠0 ∧ g=C β*(D+J) := by
  have hsmall : ∀ p∈adjoin W D,p.natDegree< B1.natDegree := by
    intro p hp
    obtain ⟨w,hw,c,rfl⟩ := split_mem hp
    have h1 : w.natDegree≤12 := hW w hw
    rw [smul_eq_C_mul]
    have h2 := natDegree_C_mul_le c D
    have h3 := natDegree_add_le w (C c*D)
    omega
  have hlow := lower_mem_of_monic_extension hsmall hg (by omega)
  obtain ⟨w,hw,β,he⟩ := split_mem hlow
  have hβ : β≠0 := by
    intro hz
    rw [he,hz,zero_smul,add_zero] at hgd
    have := hW w hw
    omega
  let J := β⁻¹ • w
  refine ⟨J,W.smul_mem _ hw,β,hβ,?_⟩
  rw [he,show C β*(D+J)=C β*D+C β*J by ring]
  have hJ : C β*J=w := by
    rw [←smul_eq_C_mul]
    exact smul_inv_smul₀ hβ w
  rw [hJ,smul_eq_C_mul,add_comm]

/-- The actual degree-twenty-four last input is B1 plus a free multiple
of D and an original lower-span term. -/
theorem actual_flag_final_high {W : Space ℝ} {D B1 f : ℝ[X]}
    (hW : ∀ p∈W,p.natDegree≤12)
    (hd : D.natDegree=20) (hb : B1.natDegree=24) (hbm : B1.Monic)
    (hf : f∈adjoin (adjoin W D) B1) (hfm : f.Monic) (hfd : f.natDegree=24) :
    ∃ G∈W, ∃ ρ : ℝ, f=B1+C ρ*D+G := by
  have hsmall : ∀ p∈adjoin W D,p.natDegree< B1.natDegree := by
    intro p hp
    obtain ⟨w,hw,c,rfl⟩ := split_mem hp
    have h1 : w.natDegree≤12 := hW w hw
    rw [smul_eq_C_mul]
    have h2 := natDegree_C_mul_le c D
    have h3 := natDegree_add_le w (C c*D)
    omega
  obtain ⟨z,hz,he⟩ := monic_head_of_extension hsmall hf hbm hfm (hfd.trans hb.symm)
  obtain ⟨G,hG,ρ,hρ⟩ := split_mem hz
  exact ⟨G,hG,ρ,by rw [he,hρ,smul_eq_C_mul]; ring⟩

#print axioms actual_flag_difference_degree
#print axioms flag_adjoin_difference
#print axioms actual_flag_final_low
#print axioms actual_flag_final_high
end
end MF25.SevenFlag
