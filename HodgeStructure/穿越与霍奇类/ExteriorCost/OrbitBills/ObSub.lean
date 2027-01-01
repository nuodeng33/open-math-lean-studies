import ObPrice

namespace FullRows
open Finset
variable {a : ℕ} (P : Tab a)

theorem mask_sub (x y : Word a) (t : Slots a) :
    mask P (x-y) t = mask P x t - mask P y t := by
  rcases t with _|i|i
  · simp [mask]
  · simp only [mask,front,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,mul_sub,sum_sub_distrib]
    ring
  · induction i using Fin.cases with
    | zero => simp [mask,back,step,mul_sub,sum_sub_distrib]; ring
    | succ i => simp [mask,back,step,mul_sub,sum_sub_distrib]; ring

theorem price_sub (x y : Word a) :
    price (x-y) ≤ price x + price y := by
  have k (u v : Dim a → ℤ) : ∑ i, |u i - v i| ≤ (∑ i, |u i|) + (∑ i, |v i|) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => abs_sub _ _
  have kx := k x.1 y.1
  have ky := k x.2.1 y.2.1
  have ks := abs_sub x.2.2 y.2.2
  simp only [price,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply]
  omega

theorem price_pos (x : Word a) (hx : x ≠ 0) : 1 ≤ price x := by
  by_contra h
  have k (v : Dim a → ℤ) : 0 ≤ ∑ i, |v i| :=
    sum_nonneg (fun _ _ => abs_nonneg _)
  have r (v : Dim a → ℤ) (hv : (∑ i, |v i|) ≤ 0) : v = 0 := by
    funext j
    exact abs_nonpos_iff.mp ((single_le_sum (f := fun i => |v i|)
      (fun _ _ => abs_nonneg _) (mem_univ j)).trans hv)

  have x1 := k x.1
  have x2 := k x.2.1
  have xs := abs_nonneg x.2.2
  unfold price at h
  exact hx (Prod.ext (r x.1 (by omega)) (Prod.ext (r x.2.1 (by omega))
    (abs_nonpos_iff.mp (by omega))))

theorem size_gap {h : ℤ} (ha : 0 < a) (hh : 1 ≤ h) :
    (Fintype.card (Slots a):ℤ) ≤ rate a h + 2 := by
  have hz (i : Fin a) : 1 ≤ column a h 1 i.castSucc := by
    simp only [column,mul_one]
    exact one_le_pow₀ hh
  have hx := sum_le_sum (s := univ) (fun i _ => hz i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hx
  have hy : (a:ℤ) ≤ mass (column a h 1) := hx
  have t := mul_le_mul hh hy (by omega) (by omega)
  simp [rate,Slots,Dim]
  linarith

end FullRows
