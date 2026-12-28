module

public import SignBudget.Critical
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

set_option autoImplicit false
open MvPolynomial
open scoped BigOperators
noncomputable section
namespace SignBudget.Pencil

/-!
# Isolating the critical values of the separable seed

The points have coordinates among the d-th roots of unity. The
weights (4d+1)^i make the last differing coordinate decisive.
-/

def omega (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

def gridPoint {d r : ℕ} (g : Grid d r) (i : Fin r) : ℂ :=
  omega d ^ (g i).val

def seedValue (d : ℕ) {r : ℕ} (z : Fin r → ℂ) : ℂ :=
  ∑ i : Fin r, (seedBase d : ℂ)^i.val *
    (z i ^ (d+1) - (d+1 : ℂ) * z i + (d+1 : ℂ))

def gridValue {d r : ℕ} (g : Grid d r) : ℂ := seedValue d (gridPoint g)

variable {d r : ℕ}

theorem card_grid (d r : ℕ) : Fintype.card (Grid d r) = d^r := by
  simp [Grid]

theorem omega_primitive (hd : 0 < d) : IsPrimitiveRoot (omega d) d :=
  Complex.isPrimitiveRoot_exp d hd.ne'

theorem gridPoint_pow (hd : 0 < d) (g : Grid d r) (i : Fin r) :
    gridPoint g i ^ d = 1 := by
  rw [gridPoint, ← pow_mul, mul_comm, pow_mul, (omega_primitive hd).pow_eq_one, one_pow]

theorem gridPoint_injective (hd : 0 < d) :
    Function.Injective (gridPoint : Grid d r → Fin r → ℂ) := by
  intro g h e
  funext i
  exact Fin.ext ((omega_primitive hd).pow_inj (g i).isLt (h i).isLt (congrFun e i))

theorem gridPoint_surj (hd : 0 < d) (z : Fin r → ℂ) (hz : ∀ i, z i ^ d = 1) :
    ∃ g : Grid d r, gridPoint g = z := by
  let _ : NeZero d := ⟨hd.ne'⟩
  choose a ha hb using fun i => (omega_primitive hd).eq_pow_of_pow_eq_one (hz i)
  exact ⟨fun i => ⟨a i, ha i⟩,funext hb⟩

theorem eval₂_objective_zero (d : ℕ) (F : Form r) (z : Fin r → ℂ) :
    eval₂ (algebraMap ℝ ℂ) z (objective d F 0) = seedValue d z := by
  simp [objective, penalty, seedValue, eval₂_sum, eval₂_mul, eval₂_add, eval₂_sub,
    eval₂_X, eval₂_pow]

theorem gridValue_eq_eval₂ (F : Form r) (g : Grid d r) :
    gridValue g = eval₂ (algebraMap ℝ ℂ) (gridPoint g) (objective d F 0) :=
  (eval₂_objective_zero d F (gridPoint g)).symm

private theorem norm_root (hd : 0 < d) {z : ℂ} (hz : z^d = 1) : ‖z‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one hz hd.ne'

private theorem root_separated_one (hd : 0 < d) {v : ℂ} (hv : v^d = 1) (hne : v ≠ 1) :
    1 ≤ (d : ℝ)*‖v-1‖ := by
  have hv1 := norm_root hd hv
  have hsum : ∑ i ∈ Finset.range d, (v^i-1) = -(d:ℂ) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hne, hv]
    simp
  have hterm (i : ℕ) (hi : i ∈ Finset.range d) : ‖v^i-1‖ ≤ (d:ℝ)*‖v-1‖ := by
    rw [← geom_sum_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    simpa [norm_pow, hv1] using (Nat.cast_le.mpr (Finset.mem_range.mp hi).le :
      (i:ℝ) ≤ d)
  have h : (d:ℝ) ≤ (d:ℝ)*((d:ℝ)*‖v-1‖) := calc
    (d:ℝ) = ‖∑ i ∈ Finset.range d, (v^i-1)‖ := by
      rw [hsum,norm_neg,Complex.norm_natCast]
    _ ≤ ∑ i ∈ Finset.range d, ‖v^i-1‖ := norm_sum_le _ _
    _ ≤ _ := by
      simpa [nsmul_eq_mul] using
        Finset.sum_le_card_nsmul _ (fun i => ‖v^i-1‖) _ hterm
  exact le_of_mul_le_mul_left (by simpa using h) (by positivity : (0:ℝ) < d)

theorem root_separated (hd : 0 < d) {z w : ℂ} (hz : z^d = 1)
    (hw : w^d = 1) (hne : z ≠ w) : 1 ≤ (d:ℝ)*‖z-w‖ := by
  have hw1 := norm_root hd hw
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by rw [hw1]; norm_num)
  have h1 : (z/w)^d = 1 := by rw [div_pow,hz,hw,div_one]
  have h2 : z/w ≠ 1 := fun h => hne ((div_eq_one_iff_eq hw0).mp h)
  have h := root_separated_one hd h1 h2
  rw [div_sub_one hw0, norm_div, hw1, div_one] at h
  exact h

private theorem seedValue_sum {d : ℕ} (z : Fin r → ℂ)
    (hz : ∀ i, z i ^ d = 1) :
    seedValue d z = ∑ i : Fin r, (seedBase d : ℂ)^i.val * ((d+1:ℂ) - d*z i) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ (z i),hz i]
  ring

theorem seedValue_ne_zero (hd : 0 < d) (hr : 0 < r) (z : Fin r → ℂ)
    (hz : ∀ i, z i ^ d = 1) : seedValue d z ≠ 0 := by
  have _ : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have h : 0 < (seedValue d z).re := by
    rw [seedValue_sum z hz, Complex.re_sum]
    apply Finset.sum_pos
    · intro i _
      have hle : (z i).re ≤ 1 := (Complex.re_le_norm _).trans (norm_root hd (hz i)).le
      have hp : 0 < (seedBase d : ℝ)^i.val := by unfold seedBase; positivity
      rw [← Complex.ofReal_natCast (seedBase d), ← Complex.ofReal_pow,
        Complex.re_ofReal_mul]
      apply mul_pos hp
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
        Complex.mul_re, Complex.natCast_im, zero_mul, sub_zero]
      nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) d)]
    · exact Finset.univ_nonempty
  intro e
  simp [e] at h


private theorem seedDiff_succ {z w : Fin (r+1) → ℂ}
    (hz : ∀ i, z i ^ d = 1) (hw : ∀ i, w i ^ d = 1) :
    seedValue d z - seedValue d w =
      (seedValue d (fun i : Fin r => z i.castSucc) -
       seedValue d (fun i : Fin r => w i.castSucc)) +
      (seedBase d : ℂ)^r * (d * (w (Fin.last r) - z (Fin.last r))) := by
  rw [seedValue_sum z hz, seedValue_sum w hw,
      seedValue_sum (fun i : Fin r => z i.castSucc) (fun i => hz i.castSucc),
      seedValue_sum (fun i : Fin r => w i.castSucc) (fun i => hw i.castSucc)]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc
    (fun i : Fin (r+1) => (seedBase d : ℂ)^i.val * ((d+1:ℂ)-d*w i))]
  simp only [Fin.val_castSucc, Fin.val_last]
  ring

private theorem seedDiff_bound (hd : 0 < d) {z w : Fin r → ℂ}
    (hz : ∀ i, z i ^ d = 1) (hw : ∀ i, w i ^ d = 1) :
    ‖seedValue d z - seedValue d w‖ ≤ (seedBase d : ℝ)^r - 1 := by
  induction r with
  | zero => simp [seedValue]
  | succ r ih =>
    rw [seedDiff_succ hz hw]
    apply (norm_add_le _ _).trans
    have hprefix := ih (z := fun i => z i.castSucc) (w := fun i => w i.castSucc)
      (fun i => hz i.castSucc) (fun i => hw i.castSucc)
    have ht : ‖w (Fin.last r)-z (Fin.last r)‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [norm_root hd (hw _), norm_root hd (hz _)]
      norm_num
    rw [norm_mul, norm_pow, Complex.norm_natCast, norm_mul, Complex.norm_natCast]
    refine (add_le_add hprefix
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d))
        (by positivity))).trans ?_
    rw [pow_succ]
    have hK : (seedBase d : ℝ) = 4*d+1 := by simp [seedBase]
    nlinarith [mul_nonneg (show 0 ≤ (seedBase d : ℝ)^r by positivity)
      (show (d : ℝ)*2 ≤ seedBase d - (1:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) d]
        |> sub_nonneg.mpr)]

theorem seedValue_inj (hd : 0 < d) {z w : Fin r → ℂ}
    (hz : ∀ i, z i ^ d = 1) (hw : ∀ i, w i ^ d = 1)
    (heq : seedValue d z = seedValue d w) : z = w := by
  induction r with
  | zero => exact Subsingleton.elim _ _
  | succ r ih =>
    let zp : Fin r → ℂ := fun i => z i.castSucc
    let wp : Fin r → ℂ := fun i => w i.castSucc
    have hz' : ∀ i, zp i ^ d = 1 := fun i => hz i.castSucc
    have hw' : ∀ i, wp i ^ d = 1 := fun i => hw i.castSucc
    have hx := seedDiff_succ hz hw
    rw [heq,sub_self] at hx
    have ht : w (Fin.last r) = z (Fin.last r) := by
      by_contra hne
      have hlo := root_separated hd (hw _) (hz _) hne
      have hh := seedDiff_bound hd hz' hw'
      have htop : ‖(seedBase d : ℂ)^r * (d*(w (Fin.last r)-z (Fin.last r)))‖ =
          ‖seedValue d zp - seedValue d wp‖ := by
        rw [← (add_eq_zero_iff_neg_eq.mp hx.symm), norm_neg]
      rw [norm_mul, norm_pow, Complex.norm_natCast, norm_mul, Complex.norm_natCast] at htop
      have h := htop.symm ▸ hh
      have h' := mul_le_mul_of_nonneg_left hlo
        (show 0 ≤ (seedBase d : ℝ)^r by positivity)
      linarith
    rw [ht,sub_self,mul_zero,mul_zero,add_zero] at hx
    have he : zp = wp := ih hz' hw' (sub_eq_zero.mp hx.symm)
    funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k,rfl⟩ | rfl
    · exact congrFun he k
    · exact ht.symm

theorem gridValue_injective (hd : 0 < d) :
    Function.Injective (gridValue : Grid d r → ℂ) := by
  intro g h heq
  exact gridPoint_injective hd (seedValue_inj hd (gridPoint_pow hd g) (gridPoint_pow hd h) heq)

theorem gridValue_ne_zero (hd : 0 < d) (hr : 0 < r) (g : Grid d r) :
    gridValue g ≠ 0 := seedValue_ne_zero hd hr _ (gridPoint_pow hd g)

theorem card_gridValue_image (hd : 0 < d) (r : ℕ) :
    (Finset.univ.image (gridValue : Grid d r → ℂ)).card = d^r := by
  rw [Finset.card_image_of_injective _ (gridValue_injective hd), Finset.card_univ, card_grid]

end SignBudget.Pencil
