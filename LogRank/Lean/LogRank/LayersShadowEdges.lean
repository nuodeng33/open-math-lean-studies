module

public import LogRank.HaloWalsh
public import LogRank.LayersCounts

/-! Weighted layers and upward edges of the binary cube. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers.Shadow

open Finset Halo

variable {r d : ℕ}

def band (u : (Fin r → ZMod 2) → ℝ) (d : ℕ) :=
  ∑ x, if cubeWeight x = d then u x else 0

def total (u : (Fin r → ZMod 2) → ℝ) (d : ℕ) :=
  ∑ x, if cubeWeight x ≤ d then u x else 0

@[simp] theorem total_zero (u : (Fin r → ZMod 2) → ℝ) : total u 0 = band u 0 := by
  simp [total,band]

theorem total_succ (u : (Fin r → ZMod 2) → ℝ) (d : ℕ) :
    total u (d+1) = total u d + band u (d+1) := by
  unfold total band
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  split_ifs <;> first | omega | simp_all

theorem total_mono {u z : (Fin r → ZMod 2) → ℝ} (h : ∀ x, u x ≤ z x) (d : ℕ) :
    total u d ≤ total z d := by
  apply sum_le_sum
  intro x _
  split
  · exact h x
  exact le_rfl

theorem band_nonneg {u : (Fin r → ZMod 2) → ℝ} (h : ∀ x, 0 ≤ u x) (d : ℕ) :
    0 ≤ band u d :=
  sum_nonneg fun x _ => ite_nonneg (h x) le_rfl

private theorem weight_step (x : Fin r → ZMod 2) (j : Fin r) (hx : x j = 0) :
    cubeWeight (x + Pi.single j 1) = cubeWeight x + 1 := by
  have he : (univ.filter fun i => (x + Pi.single j 1 : Fin r → ZMod 2) i ≠ 0) =
      insert j (univ.filter fun i => x i ≠ 0) := by
    ext i
    by_cases h : i = j
    · simp [h,hx]
    simp [h]
  unfold cubeWeight
  rw [he, card_insert_of_notMem (by simp [hx])]

theorem up_edges (u z : (Fin r → ZMod 2) → ℝ) (hz : ∀ x, 0 ≤ z x)
    (h : ∀ x (j : Fin r), x j = 0 → u x ≤ z (x + Pi.single j 1)) (d : ℕ) :
    band u d * ((r : ℝ) - d) ≤ band z (d+1) * ((d : ℝ) + 1) := by
  let f (x : Fin r → ZMod 2) := if cubeWeight x = d then u x else 0
  let g (x : Fin r → ZMod 2) := if cubeWeight x = d+1 then z x else 0
  have hf (x : Fin r → ZMod 2) : f x * ((r : ℝ) - d) =
      ∑ j, if x j = 0 then f x else 0 := by
    have hc : (univ.filter fun j => x j = 0).card + cubeWeight x = r :=
      (card_filter_add_card_filter_not (fun j => x j = 0)).trans
        (by rw [card_univ,Fintype.card_fin])
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    by_cases he : cubeWeight x = d
    · rw [he] at hc
      congr 1
      exact sub_eq_iff_eq_add.mpr (by exact_mod_cast hc.symm)
    simp [f,he]
  have hg (x : Fin r → ZMod 2) : g x * ((d : ℝ) + 1) =
      ∑ j, if x j ≠ 0 then g x else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    by_cases he : cubeWeight x = d+1
    · congr 1
      exact_mod_cast he.symm
    simp [g,he]
  change (∑ x, f x) * _ ≤ (∑ x, g x) * _
  rw [sum_mul, sum_mul]
  simp_rw [hf,hg]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin r → ZMod 2)))]
  apply sum_le_sum
  intro j _
  let e : Fin r → ZMod 2 := Pi.single j 1
  rw [← Equiv.sum_comp (Equiv.addRight e) (fun x => if x j ≠ 0 then g x else 0)]
  apply sum_le_sum
  intro x _
  have hi : (x+e) j ≠ 0 ↔ x j = 0 := by
    rw [Pi.add_apply,show e j = 1 by simp [e]]
    exact (by decide : ∀ b : ZMod 2, b+1 ≠ 0 ↔ b = 0) (x j)
  change (if x j = 0 then f x else 0) ≤ if (x+e) j ≠ 0 then g (x+e) else 0
  by_cases hx : x j = 0
  · rw [ite_eq_left hx,ite_eq_left (hi.mpr hx)]
    by_cases hd : cubeWeight x = d
    · have he := (weight_step x j hx).trans (congrArg Nat.succ hd)
      simpa [f,g,hd,e,he] using h x j hx
    rw [show f x = 0 from ite_eq_right hd]
    exact ite_nonneg (hz _) le_rfl
  rw [ite_eq_right hx,ite_eq_right (mt hi.mp hx)]

end LogRank.Layers.Shadow
