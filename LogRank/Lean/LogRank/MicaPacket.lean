module

public import LogRank.MicaMonotone

/-! Ordered symmetric tensors and the full energy of their first derivative in Fock normalization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I H J T X : Type} [Fintype I] [Fintype H] [Fintype J] [Fintype T]
    {A B C D P Q : Matrix I I ℝ} {U : Matrix I H ℝ} {V : Matrix I J ℝ}
    {v w : I → ℝ} {n m d k : ℕ} {a b c t R ε : ℝ}

structure Packet (I : Type) where
  form : (j : ℕ) → Tape I (j+1) → ℝ
  sym : ∀ j, Sym (form j)

def score (d : ℕ) (ε : ℝ) (p : Packet I) (A : Matrix I I ℝ) :=
  ε + ∑ j ∈ range d, energy A (p.form j) / ((j+1).factorial : ℝ)

def upper (d : ℕ) (ε : ℝ) (p : Packet I) :=
  ε + ∑ j ∈ range d, 2^(j+1) * en (p.form j) / ((j+1).factorial : ℝ)

def response (d : ℕ) (p : Packet I) (A : Matrix I I ℝ) (v : I → ℝ) :=
  ∑ j ∈ range d, energy A (marked v (p.form j)) / (j.factorial : ℝ)

theorem score_lower (ha : A.PosSemidef) (p : Packet I) (d : ℕ) (ε : ℝ) :
    ε ≤ score d ε p A :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => div_nonneg (energy_nn ha _) (by positivity))

theorem score_upper (ha : A.PosSemidef) (hh : ((2:ℝ) • (1 : Matrix I I ℝ) - A).PosSemidef)
    (p : Packet I) (d : ℕ) (ε : ℝ) :
    score d ε p A ≤ upper d ε p :=
  add_le_add le_rfl (sum_le_sum fun _ _ => div_le_div_of_nonneg_right
    (energy_cap ha zero_le_two hh _) (by positivity))

theorem score_mono (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : (B-A).PosSemidef) (p : Packet I) (d : ℕ) (ε : ℝ) :
    score d ε p A ≤ score d ε p B :=
  add_le_add le_rfl (sum_le_sum fun _ _ => div_le_div_of_nonneg_right
    (energy_mono ha hb h _) (by positivity))

theorem score_gain (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : 0 ≤ c) (hs : (B-A-c • vecMulVec v v).PosSemidef)
    (p : Packet I) (d : ℕ) (ε : ℝ) :
    score d ε p A + c * response d p A v ≤ score d ε p B := by
  rw [score,score,response,add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  apply le_trans _ (div_le_div_of_nonneg_right (increment ha hb hc hs (p.sym j)) (by positivity))
  rw [add_div,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply add_le_add le_rfl
  apply le_of_eq
  field_simp

end LogRank.Mica
