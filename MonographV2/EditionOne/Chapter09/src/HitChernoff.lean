module
public import ShellFailure
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Real
open scoped BigOperators
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
def hitMask {n : ℕ} (H : Finset Ω) (X : Fin n → Ω) : Finset (Fin n) :=
  univ.filter fun i=>X i∈H
def fewHits (H : Finset Ω) (n m : ℕ) : Finset (Fin n → Ω) :=
  univ.filter fun X=>(hitMask H X).card<m

/-- Exact Bernoulli exponential moment, by product counting on the finite
uniform product (not an assumed moment generating function). -/
theorem hit_exp_moment (H : Finset Ω) (n : ℕ) :
    ∑X : Fin n → Ω, exp (-((hitMask H X).card:ℝ)) =
    ((Fintype.card Ω:ℝ) - (1-exp (-1)) * H.card)^n := by
  classical
  let g (x:Ω) : ℝ := if x∈H then exp (-1) else 1
  have h (X : Fin n → Ω) : (∏i,g (X i))=exp (-((hitMask H X).card:ℝ)) := by
    have he (i:Fin n) : g (X i) = exp (if X i∈H then (-1:ℝ) else 0) := by
      dsimp [g];split_ifs <;> simp
    simp only [he,← Real.exp_sum,←sum_filter,sum_const,nsmul_eq_mul,mul_neg_one,hitMask]
  have hg : ∑x:Ω,g x = (Fintype.card Ω:ℝ)-(1-exp (-1))*H.card := by
    have e (x:Ω) : g x=1 + (if x∈H then exp (-1)-1 else 0) := by
      dsimp [g];split_ifs <;> ring
    simp only [e,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,Finset.sum_ite_mem,
      univ_inter];ring
  rw [←hg,Finset.sum_pow' Finset.univ g n]
  simp only [Fintype.piFinset_univ, h]

theorem few_hits_chernoff {n m : ℕ} (H : Finset Ω) (hn : 0<Fintype.card Ω)
    (hμ : 2*(m:ℝ) ≤ n*((H.card:ℝ)/Fintype.card Ω)) :
    ((fewHits H n m).card:ℝ) / (Fintype.card Ω:ℝ)^n ≤ exp (-(m:ℝ)/4) := by
  classical
  let C:ℝ:=Fintype.card Ω
  let B:ℝ:=H.card
  let u:=1-exp (-1)
  have hc : 0<C := Nat.cast_pos.mpr hn
  have hb : 0≤B := Nat.cast_nonneg _
  have hbc : B≤C := by dsimp only [B,C];exact_mod_cast H.card_le_univ
  have he : (8:ℝ)/3 ≤ exp 1 := by
    have h:=Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢;linarith
  have hu : (5:ℝ)/8 ≤ u := by
    rw [show u = 1 - 1/exp 1 by dsimp [u];rw [Real.exp_neg];ring]
    have hi : (1:ℝ)/exp 1 ≤ 3/8 := (div_le_iff₀ (exp_pos _)).mpr (by linarith)
    linarith
  have hu1 : u≤1 := by dsimp [u];linarith [exp_pos (-1)]
  have hlow : 0≤C-u*B := by nlinarith only [hbc,mul_le_mul_of_nonneg_right hu1 hb]
  have cprob : ((fewHits H n m).card:ℝ) * exp (-(m:ℝ)) ≤ (C-u*B)^n := by
    rw [show (C-u*B)^n = ∑X : Fin n → Ω,exp (-((hitMask H X).card:ℝ)) from (hit_exp_moment H n).symm]
    calc
      _ = ∑_ ∈ fewHits H n m, exp (-(m:ℝ)) := by simp
      _ ≤ ∑X ∈ fewHits H n m, exp (-((hitMask H X).card:ℝ)) := by
        apply sum_le_sum;intro X hX
        apply exp_le_exp.mpr;apply neg_le_neg
        exact_mod_cast (mem_filter.mp hX).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>(exp_pos _).le)
  have hpow : ((C-u*B)/C)^n ≤ exp ((n:ℝ)*(-(u*(B/C)))) := by
    rw [exp_natCast_mul];apply pow_le_pow_left₀ (div_nonneg hlow hc.le)
    calc
      _ = -(u*(B/C))+1 := by field_simp;ring
      _ ≤ _ := Real.add_one_le_exp _
  have hdiv : ((fewHits H n m).card:ℝ)/C^n * exp (-(m:ℝ)) ≤ exp ((n:ℝ)*(-(u*(B/C)))) := by
    apply le_trans _ hpow
    rw [div_pow];apply (le_div_iff₀ (pow_pos hc n)).mpr
    convert cprob using 1; field_simp
  have hmul := mul_le_mul_of_nonneg_right hdiv (exp_pos (m:ℝ)).le
  rw [mul_assoc,←exp_add,neg_add_cancel,exp_zero,mul_one,←exp_add] at hmul
  apply hmul.trans;apply exp_le_exp.mpr
  change 2*(m:ℝ)≤(n:ℝ)*(B/C) at hμ
  have hmn := mul_le_mul_of_nonneg_left hμ (show 0≤u by linarith)
  nlinarith only [hmn,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg m)]
end StructureCompetition.Angular.WeightedCube
