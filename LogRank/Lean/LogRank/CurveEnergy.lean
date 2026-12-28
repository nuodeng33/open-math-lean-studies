module

public import LogRank.SlopeBound

/-! A finite sum of squares of all coefficients. Zero-padding
does not change it. The cost of a constant bounded vector is
at most the ambient dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Polynomial
variable {n d k r : ℕ} {a b M : ℝ} {P : ℝ[X]}

abbrev Vec (r : ℕ) := Fin r → ℝ
abbrev Curve (r : ℕ) := Fin r → ℝ[X]

variable {g : Curve r} {p q : Vec r}

def coord (g : Curve r) (j : ℕ) : Vec r := fun i => (g i).coeff j
def atTime (g : Curve r) (a : ℝ) : Vec r := fun i => (g i).eval a
def top (g : Curve r) := univ.sup (fun i => (g i).natDegree)
def level (g : Curve r) (j : ℕ) := ∑ i, (coord g j i)^2
def energy (g : Curve r) := ∑ j ∈ range (top g+1), level g j
def flat (p : Vec r) : Curve r := fun i => C (p i)
def unit (p : Vec r) := ∀ i, |p i| ≤ 1

theorem high_zero (h : top g < n) (i : Fin r) : coord g n i = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
    (le_sup (s := univ) (f := fun i => (g i).natDegree) (mem_univ i)) h)

theorem level_nonneg (g : Curve r) (n : ℕ) : 0 ≤ level g n :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_nonneg (g : Curve r) : 0 ≤ energy g :=
  sum_nonneg fun _ _ => level_nonneg _ _

theorem energy_eq (h : top g < n) : energy g = ∑ j ∈ range n, level g j := by
  apply sum_subset (range_mono h)
  intro j _ hj
  have he : top g < j := Nat.le_of_not_gt (fun hk => hj (mem_range.mpr hk))
  simp [level,high_zero he]

theorem level_le (g : Curve r) (n : ℕ) : level g n ≤ energy g := by
  rw [energy_eq (show top g < (top g+n+1) by omega)]
  exact single_le_sum (fun j _ => level_nonneg g j) (mem_range.mpr (by omega : n < top g + n + 1))

theorem flat_energy (hp : unit p) : energy (flat p) ≤ r := by
  have ht : top (flat p) < 1 := by simp [top,flat]
  rw [energy_eq ht,sum_range_one,level]
  have hx (i : Fin r) : (coord (flat p) 0 i)^2 ≤ 1 := by
    simp only [coord,flat,coeff_C_zero]
    have hs := abs_le.mp (hp i)
    nlinarith [hs.1,hs.2]
  simpa using sum_le_card_nsmul univ _ 1 (fun i _ => hx i)

def dot (p q : Vec r) := ∑ i, p i * q i
def probe (g : Curve r) (q : Vec r) : ℝ[X] := ∑ i, C (q i) * g i

theorem probe_coeff (g : Curve r) (q : Vec r) (n : ℕ) :
    (probe g q).coeff n = dot (coord g n) q := by
  rw [probe,finsetSum_coeff,dot]
  exact sum_congr rfl fun i _ => by rw [coeff_C_mul,mul_comm];rfl

theorem probe_value (g : Curve r) (q : Vec r) (a : ℝ) :
    (probe g q).eval a = dot (atTime g a) q := by
  rw [probe,eval_finsetSum,dot]
  exact sum_congr rfl fun i _ => by rw [eval_mul,eval_C,mul_comm];rfl

theorem probe_bound (g : Curve r) (hq : unit q) (n : ℕ) :
    |(probe g q).coeff n| ≤ (energy g + r) / 2 := by
  rw [probe_coeff,dot]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, ((coord g n i)^2 + 1)/2 := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      apply (mul_le_of_le_one_right (abs_nonneg _) (hq i)).trans
      nlinarith [sq_nonneg (|coord g n i|-1),sq_abs (coord g n i)]
    _ ≤ _ := by
      rw [← sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      exact div_le_div_of_nonneg_right (add_le_add_left (level_le _ _) _) (by norm_num)

end LogRank.Saddle
