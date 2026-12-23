module

public import StructureCompetition.BinaryForms.ExponentialLoss
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! At the empirical parameter k/d the kth binomial mass is a largest term of a probability vector. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k j : ℕ} {s : ℝ}

def binMass (d : ℕ) (s : ℝ) (j : ℕ) := s^j*(1-s)^(d-j)*(d.choose j:ℝ)

theorem mass_sum (d : ℕ) (s : ℝ) : ∑ j∈Finset.range (d+1), binMass d s j=1 := by
  simp only [binMass,←add_pow,add_sub_cancel,one_pow]

theorem mass_nonnegative (d j : ℕ) (hs : 0≤s) (hu : s≤1) : 0≤binMass d s j :=
  mul_nonneg (mul_nonneg (pow_nonneg hs _) (pow_nonneg (sub_nonneg.mpr hu) _)) (Nat.cast_nonneg _)

theorem mass_step (s : ℝ) (hj : j<d) :
    binMass d s (j+1)*((j+1:ℝ)*(1-s))=binMass d s j*(((d:ℝ)-j)*s) := by
  have hh := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq d j)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub hj.le] at hh
  rw [binMass,binMass,pow_succ,show d-j=d-(j+1)+1 by omega,pow_succ (1-s)]
  linear_combination s^j*s*(1-s)^(d-(j+1))*(1-s)*hh

theorem mass_compare (hj : j<d) (hs : 0≤s) (hu : s<1) (hk : d*s=(k:ℝ)) :
    (j<k → binMass d s j≤binMass d s (j+1)) ∧
    (k≤j → binMass d s (j+1)≤binMass d s j) := by
  have hp := mul_pos (show 0<(j:ℝ)+1 by positivity) (sub_pos.mpr hu)
  have hn := mass_nonnegative d j hs hu.le
  constructor
  · intro hl
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [mass_step s hj]
    apply mul_le_mul_of_nonneg_left _ hn
    have ht : (j:ℝ)+1≤k := by exact_mod_cast hl
    linarith only [ht,hk,hs]
  intro hl
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [mass_step s hj]
  apply mul_le_mul_of_nonneg_left _ hn
  have ht : (k:ℝ)≤j := by exact_mod_cast hl
  linarith only [ht,hk,hu]

theorem mass_maximum (hk : k<d) (hs : 0≤s) (hu : s<1) (he : d*s=(k:ℝ))
    (hj : j≤d) : binMass d s j≤binMass d s k := by
  have hv : ∀ a b : ℕ, a≤b → b≤k → binMass d s a≤binMass d s b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih =>
      intro hb
      exact (ih (by omega)).trans ((mass_compare (by omega : b<d) hs hu he).1 hb)
  rcases le_total j k with hl|hl
  · exact hv _ _ hl le_rfl
  induction j, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ j hl ih => exact ((mass_compare (by omega : j<d) hs hu he).2 hl).trans (ih (by omega))

theorem mass_peak (hk : k<d) :
    1/(d+1:ℝ)≤binMass d (k/d) k ∧ binMass d (k/d) k≤1 := by
  let s := (k:ℝ)/d
  have hd := Nat.zero_lt_of_lt hk
  have hs : 0≤s := by unfold s;positivity
  have hu : s<1 := (div_lt_one (by positivity : 0<(d:ℝ))).mpr (by exact_mod_cast hk)
  have he : d*s=(k:ℝ) := mul_div_cancel₀ _ (by positivity)
  constructor
  · have ht := Finset.sum_le_sum (s := Finset.range (d+1))
      (f := binMass d s) (g := fun _ => binMass d s k)
      (fun _ hj => mass_maximum hk hs hu he (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    rw [mass_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at ht
    exact (div_le_iff₀ (by positivity)).mpr (ht.trans_eq (mul_comm _ _))
  exact (Finset.single_le_sum (fun j _ => mass_nonnegative d j hs hu.le)
    (Finset.mem_range.mpr (by omega : k<d+1))).trans_eq (mass_sum _ _)

end
end StructureCompetition.BinaryForms
