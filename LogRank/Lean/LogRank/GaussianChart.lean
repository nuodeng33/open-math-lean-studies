module

public import LogRank.GaussianPrices
public import LogRank.VolumeChart

/-! Bounded coordinates for all finite Boolean tables. The column
vectors are actual sign readings on the pivot rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {q : Y → ℝ} {d n : ℕ} {v : Y → I → ℝ} {f : X → Y → Bool}

theorem bit_chart (f : X → Y → Bool) :
    ∃ (z : X → Fin (Paths.signed f).rank → ℝ)
      (v : Y → Fin (Paths.signed f).rank → ℝ),
      (∀ x, z x ⬝ᵥ z x ≤ (bitMatrix f).rank + (1:ℝ)) ∧
      (∀ y, v y ⬝ᵥ v y ≤ (bitMatrix f).rank + (1:ℝ)) ∧
      (∀ x y, z x ⬝ᵥ v y = Paths.signed f x y) := by
  obtain ⟨D⟩ := Charts.chart (Paths.signed f)
  have hu (w : Saddle.Vec (Paths.signed f).rank) (h : Saddle.unit w) :
      w ⬝ᵥ w ≤ (bitMatrix f).rank + (1:ℝ) := by
    calc
      _ ≤ ∑ _ : Fin (Paths.signed f).rank, (1:ℝ) := by
        apply sum_le_sum
        intro i _
        rw [← sq]
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = ((Paths.signed f).rank : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast Paths.signed_rank f
  have hf : ∀ x y, |Paths.signed f x y| ≤ 1 := by
    intro x y
    cases h : f x y <;> simp [Paths.signed,h]
  exact ⟨D.row,D.col,fun x => hu _ (D.small x),fun y => hu _ (D.polar hf y).1,D.value⟩

def signCost (z : X → I → ℝ) (v : Y → I → ℝ) (t : ℝ)
    (A : X → Matrix X I ℝ) (d : ℕ) :=
  powerAt d v (bill z t A)

theorem self_fit (z : X → I → ℝ) (ht : 0 < t) :
    ∃ A, Fit z t (Matrix.of z) A := by
  classical
  exact fit ht (1 : Matrix I I ℝ) (Matrix.mul_one _)

omit [Fintype Y] in
theorem sign_bounds {z : X → I → ℝ} {A : X → Matrix X I ℝ}
    (he : ∀ x y, z x ⬝ᵥ v y = Paths.signed f x y)
    (hv : ∀ y, v y ⬝ᵥ v y ≤ (bitMatrix f).rank + (1:ℝ))
    (ht : 0 < t) (h : Fit z t (Matrix.of z) A) (x : X) (y : Y) (d : ℕ) :
    1 ≤ signCost z v t A d x y ∧
      signCost z v t A d x y ≤ (1+((bitMatrix f).rank + (1:ℝ))/t)^d := by
  classical
  have hh : ((Matrix.of z *ᵥ v y) x)^2 = 1 := by
    change (z x ⬝ᵥ v y)^2 = _
    rw [he]
    cases hxy : f x y <;> simp [Paths.signed,hxy]
  have hu := h.cost_floor ht.le x (v y)
  have hm := h.cost_cap ht x (v y) 1 (Matrix.mul_one _)
  rw [hh] at hu
  rw [hh,one_mulVec] at hm
  exact ⟨one_le_pow₀ hu,pow_le_pow_left₀ (zero_le_one.trans hu)
    (hm.trans (add_le_add_right (div_le_div_of_nonneg_right (hv y) ht.le) _)) d⟩

theorem mean_bounds {g : X → Y → ℝ} {b : ℝ} (hp : Paths.Mass p) (hq : Paths.Mass q)
    (h : ∀ x y, 1 ≤ g x y ∧ g x y ≤ b) :
    1 ≤ avg p q g ∧ avg p q g ≤ b := by
  have hc (a : ℝ) : avg p q (fun _ _ => a) = a := by
    simp only [avg,← Finset.sum_mul,hp.2,hq.2,one_mul]
  have hm {s t : X → Y → ℝ} (he : ∀ x y, s x y ≤ t x y) : avg p q s ≤ avg p q t :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he i j) (hq.1 j)) (hp.1 i)
  exact ⟨(hc 1).ge.trans (hm fun x y => (h x y).1),
    (hm fun x y => (h x y).2).trans (hc b).le⟩

end LogRank.Angle
