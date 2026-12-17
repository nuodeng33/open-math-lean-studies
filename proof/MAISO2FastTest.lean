module

public import MAISO2Sampling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Exponential confidence with a continuation, directly as
an induction on actual Bernoulli calls. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}


open Real (exp exp_pos one_le_exp_iff exp_add abs_exp_sub_one_sub_id_le add_one_le_exp)
variable {p a d B : ℝ} {M : ℕ}

theorem mgf (hp : p ∈ Icc (0:ℝ) 1) (ha : |a| ≤ 1) :
    (1-p)*exp (-a*p)+p*exp (a*(1-p)) ≤ exp (a^2) := by
  have hr : 0 ≤ 1-p := sub_nonneg.mpr hp.2
  have aux (s : ℝ) (hs : |s| ≤ |a|) : exp s ≤ 1+s+a^2 := by
    have he := (abs_le.mp (abs_exp_sub_one_sub_id_le (hs.trans ha))).2
    linarith only [he,sq_abs s,sq_abs a,pow_le_pow_left₀ (abs_nonneg s) hs 2]
  have hl := aux (-a*p) (by rw [abs_mul,abs_neg,abs_of_nonneg hp.1]
                            exact mul_le_of_le_one_right (abs_nonneg _) hp.2)
  have hu := aux (a*(1-p)) (by rw [abs_mul,abs_of_nonneg hr]
                               exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [hp.1]))
  linarith only [mul_le_mul_of_nonneg_left hl hr,mul_le_mul_of_nonneg_left hu hp.1,
    add_one_le_exp (a^2)]

def bank (a N p j k : ℝ) := exp (a*(j+k*p-N*p)+(k-2*N)*a^2)

def capital (a N p j k : ℝ) := bank a N p j k + bank (-a) N p j k

theorem bank_step (hp : p ∈ Icc (0:ℝ) 1) (ha : |a| ≤ 1) (N j k : ℝ) :
    (1-p)*bank a N p j k + p*bank a N p (j+1) k ≤ bank a N p j (k+1) := by
  let s := a*(j+(k+1)*p-N*p)+(k-2*N)*a^2
  have h := mul_le_mul_of_nonneg_right (mgf hp ha) (exp_pos s).le
  rw [add_mul,mul_assoc (1-p),mul_assoc p,←exp_add,←exp_add,←exp_add] at h
  unfold bank
  unfold s at h
  convert h using 1 <;> ring_nf

theorem capital_step (hp : p ∈ Icc (0:ℝ) 1) (ha : |a| ≤ 1) (N j k B : ℝ) :
    (1-p)*(B+capital a N p j k) + p*(B+capital a N p (j+1) k) ≤
      B+capital a N p j (k+1) := by
  unfold capital
  linarith only [bank_step hp ha N j k, bank_step hp (a:=-a) (by rwa [abs_neg]) N j k]

theorem capital_floor (ha : 0 < a) (N p j : ℝ) (h : 2*N*a ≤ |j-N*p|) :
    1 ≤ capital a N p j 0 := by
  unfold capital bank
  rcases le_total 0 (j-N*p) with hl|hl
  · rw [abs_of_nonneg hl] at h
    exact le_add_of_le_of_nonneg (one_le_exp_iff.mpr
      (by linarith only [mul_le_mul_of_nonneg_right h ha.le])) (exp_pos _).le
  · rw [abs_of_nonpos hl] at h
    exact le_add_of_nonneg_of_le (exp_pos _).le (one_le_exp_iff.mpr
      (by linarith only [mul_le_mul_of_nonneg_right h ha.le]))

#print axioms capital_step
#print axioms capital_floor

omit [Fintype G] in
theorem fast_test (q : Q) (P : Premise Q K) (hz : ζ ∈ Ico (0:ℝ) (1/2))
    (hd : 0 < d) (hu : d ≤ 1) (hB : 0 ≤ B)
    (h : ∀ z : Coin, guarantees (fun π i x => P π i x ∧ dist z (π q) < d) ζ M B)
    (N : ℕ) (hN : 0 < (N:ℝ)) :
    guarantees P ζ (M+N) (B + 2*exp (-(N:ℝ)*((1-2*ζ)*d/2)^2)) := by
  let a := (1-2*ζ)*d/2
  have hb : 0 < 1-2*ζ := by linarith [hz.2]
  have ha : 0 < a := by unfold a; positivity
  have ha' : |a| ≤ 1 := by
    rw [abs_of_pos ha];unfold a
    linarith [mul_le_of_le_one_right hb.le hu,hz.1]
  have aux (k : ℕ) (j : ℝ) :
      ∃ g : Payoff Q K, Plan Q K ζ (M+k) g ∧ ∀ π i x, P π i x →
        g π i x ≤ B + capital a N (freqAt ζ π q) j k := by
    induction k generalizing j with
    | zero =>
      obtain ⟨g,hg,hg'⟩ := h (estimate ζ N j)
      refine ⟨g,hg,?_⟩
      intro π i x hp
      rw [Nat.cast_zero]
      by_cases he : |j-(N:ℝ)*freqAt ζ π q| < (N:ℝ)*(1-2*ζ)*d
      · exact (hg' π i x ⟨hp,estimate_dist hz hN q π he⟩).trans
          (le_add_of_nonneg_right (by unfold capital bank; positivity))
      · exact (hg.bounds hz π i x).2.trans (le_add_of_nonneg_of_le hB
          (capital_floor ha _ _ _ (by unfold a;linarith)))
    | succ k ih =>
      obtain ⟨u,hu,hu'⟩ := ih j
      obtain ⟨v,hv,hv'⟩ := ih (j+1)
      refine ⟨_,Plan.ask q hu hv,?_⟩
      intro π i x hp
      obtain ⟨hl,hr⟩ := freq_unit hz π q
      rw [Nat.cast_succ]
      exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (hu' π i x hp) (sub_nonneg.mpr hr))
        (mul_le_mul_of_nonneg_left (hv' π i x hp) hl)) (capital_step ⟨hl,hr⟩ ha' _ _ _ _)
  obtain ⟨g,hg,hg'⟩ := aux N 0
  refine ⟨g,hg,?_⟩
  intro π i x hp
  apply le_trans (hg' π i x hp)
  unfold capital bank a
  exact le_of_eq (by ring_nf)

#print axioms fast_test

end
end MAIS.O2.Radius
