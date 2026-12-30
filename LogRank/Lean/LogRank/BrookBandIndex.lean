module

public import LogRank.BrookBandBasis
public import LogRank.ArcBandSlices

/-! Singular bands, including the terminal complement, in the chosen coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d : ℕ} {v : Coef Z d}

open Sobolev
variable {I : Type} {j N : ℕ}

def prefixBand (a : I → ℕ) (j : ℕ) : Matrix I I ℝ :=
  diagonal fun u => if a u ≤ j then 1 else 0

def exactBand (a : I → ℕ) (j : ℕ) : Matrix I I ℝ :=
  diagonal fun u => if a u = j then 1 else 0

theorem prefixBand_symm (a : I → ℕ) (j : ℕ) : (prefixBand a j)ᵀ = prefixBand a j :=
  diagonal_transpose _

theorem exactBand_symm (a : I → ℕ) (j : ℕ) : (exactBand a j)ᵀ = exactBand a j :=
  diagonal_transpose _

theorem exactBand_zero (a : I → ℕ) : exactBand a 0 = prefixBand a 0 := by
  simp [exactBand,prefixBand]

theorem exactBand_succ (a : I → ℕ) (j : ℕ) :
    exactBand a (j+1) = prefixBand a (j+1) - prefixBand a j := by
  rw [exactBand,prefixBand,prefixBand,diagonal_sub]
  congr 1
  funext i
  split_ifs <;> first | omega | norm_num

theorem hasBand (v : Coef Z d) (N : ℕ) (u : Key Z d) :
    ∃ j : ℕ, j = N+1 ∨ reg j ≤ (Arc.Sharp.axis (kernel v)).d u :=
  ⟨N+1,Or.inl rfl⟩

/-- Index zero contains the full singular spectrum above one. -/
def band (v : Coef Z d) (N : ℕ) (u : Key Z d) : ℕ :=
  Nat.find (hasBand v N u)

theorem band_bound (v : Coef Z d) (N : ℕ) (u : Key Z d) :
    band v N u ≤ N+1 :=
  Nat.find_min' (hasBand v N u) (Or.inl rfl)

theorem band_le (v : Coef Z d) (hj : j ≤ N) (u : Key Z d) :
    band v N u ≤ j ↔ reg j ≤ (Arc.Sharp.axis (kernel v)).d u := by
  constructor
  · intro h
    have hs : band v N u = N+1 ∨ reg (band v N u) ≤ (Arc.Sharp.axis (kernel v)).d u :=
      Nat.find_spec (hasBand v N u)
    exact (antitone_nat_of_succ_le reg_decr h).trans (hs.resolve_left (by omega))
  intro h
  exact Nat.find_min' (hasBand v N u) (Or.inr h)

theorem prefixBand_full (v : Coef Z d) (hj : N < j) :
    prefixBand (band v N) j = 1 := by
  ext i k
  have h : band v N i ≤ j := (band_bound v N i).trans hj
  simp [prefixBand,diagonal_apply,Matrix.one_apply,h]

theorem G_prefix (v : Coef Z d) (N j : ℕ) :
    Arc.G v N j = Q v * prefixBand (band v N) j * (Q v)ᵀ := by
  by_cases h : j ≤ N
  · rw [Arc.G,ite_eq_left h,Arc.Sharp.cut,PairBand.Spectrum.blockOf]
    unfold BinaryGrowth.rebuild Q prefixBand
    ext i k
    simp only [Matrix.mul_apply,diagonal_apply,PairLaw.ind,Arc.Sharp.keep,mem_filter,
      mem_univ,true_and,band_le v h]
  have hj := lt_of_not_ge h
  rw [Arc.G_end v hj,prefixBand_full v hj,Matrix.mul_one,Q_left]

theorem J_exact (v : Coef Z d) (N j : ℕ) :
    Arc.J v N j = Q v * exactBand (band v N) j * (Q v)ᵀ := by
  cases j with
  | zero => rw [Arc.J_zero,exactBand_zero,G_prefix]
  | succ j =>
    rw [Arc.J_succ,exactBand_succ,Matrix.mul_sub,Matrix.sub_mul,G_prefix,G_prefix]

theorem Q_prefix (v : Coef Z d) (N j : ℕ) :
    Q v * prefixBand (band v N) j = Arc.G v N j * Q v := by
  rw [G_prefix,Matrix.mul_assoc _ (Q v)ᵀ,Q_right,Matrix.mul_one]

theorem Q_exact (v : Coef Z d) (N j : ℕ) :
    Q v * exactBand (band v N) j = Arc.J v N j * Q v := by
  rw [J_exact,Matrix.mul_assoc _ (Q v)ᵀ,Q_right,Matrix.mul_one]

end LogRank.Square.Fast.Brook
