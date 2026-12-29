module

public import LogRank.PeriodSelection

/-! A uniform volume bound after rescaling selected columns of a nonsingular sign matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

open Module
variable {h m c L : ℕ} {v : Y → Fin h → ℝ} {B S : Finset Y}
  {M : Matrix (Fin h) (Fin h) ℝ}

theorem integer_volume (A : Matrix (Fin h) (Fin h) ℝ)
    (hv : ∀ i j, (A i j)^2 = 1) (hd : A.det ≠ 0) : 1 ≤ |A.det| := by
  let Z := Matrix.of fun i j => if A i j = 1 then (1:ℤ) else -1
  have hm : A = Z.map (fun a : ℤ => (a:ℝ)) := by
    ext i j
    rcases sq_eq_one_iff.mp (hv i j) with he|he <;> simp [Z,he]
  have hi : A.det = (Z.det : ℝ) := by rw [hm,Int.cast_det]
  have ha : Z.det ≠ 0 := fun hz => hd (by rw [hi,hz,Int.cast_zero])
  rw [hi]
  exact_mod_cast Int.one_le_abs ha

theorem tiny_entry {v : Fin h → ℝ} (hv : en v ≤ h) (i : Fin h) : |v i| ≤ h := by
  rw [en_sum] at hv
  have hs : (v i)^2 ≤ h := (single_le_sum (fun j _ => sq_nonneg (v j)) (mem_univ i)).trans hv
  have hp : (1:ℝ) ≤ h := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos i)
  nlinarith only [hs,hp,sq_abs (v i)]

theorem small_volume (hh : 0 < h) (hl : h < 2^L)
    {A : Matrix (Fin h) (Fin h) ℝ} (he : ∀ i j, |A i j| ≤ h) :
    |A.det| < (2:ℝ)^(2*L*h) := by
  apply lt_of_le_of_lt (det_product_bound _ (fun _ => h) he)
  rw [prod_const,card_univ,Fintype.card_fin]
  have hu : (h.factorial : ℝ) ≤ (h : ℝ)^h := by exact_mod_cast Nat.factorial_le_pow h
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu (by positivity))
  rw [← sq,← pow_mul,show 2*L*h = L*(h*2) by ring,pow_mul (2:ℝ) L]
  exact pow_lt_pow_left₀ (by exact_mod_cast hl) (by positivity) (by positivity)

theorem reweight (hh : 0 < h) (hl : h < 2^L)
    (A : Matrix (Fin h) (Fin h) ℝ) (Q : Finset (Fin h))
    (ha : ∀ j, en (M *ᵥ A.col j) ≤ h)
    (hq : ∀ j ∈ Q, en ((2:ℝ)^(8*L) • (M *ᵥ A.col j)) ≤ h) :
    |M.det| * |A.det| * 2^(8*L*Q.card) < (2:ℝ)^(2*L*h) := by
  let z := fun j => if j ∈ Q then (2:ℝ)^(8*L) else 1
  have hd : (Matrix.diagonal z).det = 2^(8*L*Q.card) := by
    rw [det_diagonal]
    unfold z
    rw [prod_ite_mem univ Q (fun _ => (2:ℝ)^(8*L)),univ_inter,prod_const,pow_mul _ (8*L)]
  have he (i j) : |(M*A*Matrix.diagonal z) i j| ≤ h := by
    rw [Matrix.mul_diagonal,mul_comm]
    change |(z j • (M *ᵥ A.col j)) i| ≤ h
    apply tiny_entry
    by_cases hj : j ∈ Q
    · simpa only [z,hj,↓reduceIte] using hq j hj
    simp only [z,hj,↓reduceIte,one_smul,ha]
  have hv := small_volume hh hl he
  rw [det_mul,det_mul,hd,abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(8*L*Q.card))] at hv
  exact hv

end LogRank.Periods
