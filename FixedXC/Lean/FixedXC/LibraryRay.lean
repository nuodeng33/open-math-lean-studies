module

public import FixedXC.LibraryGrid

/-! Keep the first k columns, and approximate the remaining d+1 columns by a single normalized ray. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Dictionary

namespace Library.Rounding

variable {n d t k : ℕ}

theorem normalize (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∃ u : Fin n → Set.Icc (0:ℝ) 1,
      ∀ b : ℝ, 0 ≤ b → b ≤ 1 → (∀ i, b * y i ≤ 1) →
        ∃ a : Set.Icc (0:ℝ) 2, ∀ i, (u i).val * a.val = b * y i := by
  let c := max 1 ‖y‖
  have hp : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  have hu (i) : y i ≤ c :=
    (le_abs_self _).trans ((show |y i| ≤ ‖y‖ by simpa using norm_le_pi_norm y i).trans
      (le_max_right _ _))
  refine ⟨fun i => ⟨y i / c,div_nonneg (hy i) hp.le,(div_le_one hp).mpr (hu i)⟩,
    fun b hb hb' h => ?_⟩
  have he : b * ‖y‖ ≤ 1 := by
    rw [← Real.norm_of_nonneg hb,←norm_smul]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hb (hy _))]
      exact h i
  have hd : b * c ≤ 1 := by
    rw [show c = max 1 ‖y‖ from rfl,mul_max_of_nonneg _ _ hb,mul_one]
    exact max_le hb' he
  refine ⟨⟨b*c,mul_nonneg hb hp.le,hd.trans (by norm_num)⟩,fun i => ?_⟩
  change y i / c * (b*c) = b * y i
  field_simp

def raw (D : Dict n (k+(d+1))) (p : Key d t) (i : Fin n) :=
  ∑ l : Fin (d+1), (D i (Fin.natAdd k l)).val * weights p l

theorem raw_nn (D : Dict n (k+(d+1))) (p : Key d t) (i : Fin n) : 0 ≤ raw D p i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (D i _).property.1 (weights_nn _ _)

theorem approx (ht : 0 < t) (D : Dict n (k+(d+1))) :
    ∃ R : Key d t → Dict n (k+1), ∀ a : Coef (k+(d+1)),
      (∀ l, (a l).val ≤ 1) → (∀ i, readout D a i ≤ 1) →
      ∃ p c, dist (readout D a) (readout (R p) c) ≤ ((d:ℝ)+1)/t := by
  choose u hu using fun p : Key d t => normalize (raw D p) (raw_nn D p)
  let R (p : Key d t) : Dict n (k+1) := fun i =>
    Fin.cons (u p i) (fun l => D i (Fin.castAdd (d+1) l))
  refine ⟨R,fun a ha hh => ?_⟩
  let x (l : Fin (d+1)) := (a (Fin.natAdd k l)).val
  obtain ⟨p,b,hb,he⟩ := rounded ht x (fun l => ⟨(a _).property.1,ha _⟩)
  let v (i : Fin n) := ∑ l : Fin k, (D i (Fin.castAdd (d+1) l)).val *
    (a (Fin.castAdd (d+1) l)).val
  let z (i : Fin n) (l : Fin (d+1)) := (D i (Fin.natAdd k l)).val
  have sum (i) : readout D a i = v i + ∑ l, z i l * x l := Fin.sum_univ_add _
  have low (i) : b * raw D p i ≤ ∑ l, z i l * x l := by
    unfold raw
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he l).1 (D i _).property.1
  have hnonneg (i) : 0 ≤ v i :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (D i _).property.1 (a _).property.1
  have hle (i) : b * raw D p i ≤ 1 := (low i).trans
    (((le_add_of_nonneg_left (hnonneg i)).trans_eq (sum i).symm).trans (hh i))
  obtain ⟨a₀,h₀⟩ := hu p b hb.1 hb.2 hle
  let c : Coef (k+1) := Fin.cons a₀ (fun l => a (Fin.castAdd (d+1) l))
  refine ⟨p,c,(dist_pi_le_iff (by positivity)).mpr fun i => ?_⟩
  have eq : readout (R p) c i = b * raw D p i + v i := by
    rw [readout,Fin.sum_univ_succ]
    simp only [R,c,Fin.cons_zero,Fin.cons_succ,h₀,v]
  rw [Real.dist_eq,sum,eq,add_comm (b * _),add_sub_add_left_eq_sub,abs_of_nonneg
    (sub_nonneg.mpr (low i)),raw,Finset.mul_sum,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin (d+1), 1/(t:ℝ) := by
      apply Finset.sum_le_sum
      intro l _
      rw [mul_left_comm b]
      change z i l * x l - z i l * _ ≤ _
      rw [←mul_sub]
      exact (mul_le_mul_of_nonneg_left (he l).2 (D i _).property.1).trans
        (mul_le_of_le_one_left (by positivity) (D i _).property.2)
    _ = _ := by simp; ring

end Library.Rounding

end FixedXC
