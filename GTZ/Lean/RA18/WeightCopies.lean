module

public import RA18.WeightModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer repetition for strict weight budgets. The extra copies
make the number of rows strictly larger than the column rank. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r : ℕ}

private theorem counts (r : ℕ) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (h : ∑ i, w i < 1) :
    ∃ m : ι → ℕ, (∀ i, r < m i) ∧ ∀ i, (∑ j, (m j:ℝ)) * w i ≤ m i := by
  let c := (Fintype.card ι : ℝ) * ((r:ℝ)+2)
  obtain ⟨N,hN⟩ := exists_nat_gt (c / (1 - ∑ i, w i))
  have hn := (div_lt_iff₀ (sub_pos.mpr h)).mp hN
  let m := fun i => ⌈(N:ℝ) * w i⌉₊ + r + 1
  have hb (i) : (m i:ℝ) ≤ (N:ℝ) * w i + ((r:ℝ)+2) := by
    have hv := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg N) (hw i).le)
    unfold m
    push_cast
    linarith
  have hs : (∑ j, (m j:ℝ)) ≤ (N:ℝ) := by
    have ht := sum_le_sum (s := univ) fun j _ => hb j
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at ht
    unfold c at hn
    linarith only [hn,ht]
  refine ⟨m,fun i => by unfold m; omega,fun i => ?_⟩
  refine (mul_le_mul_of_nonneg_right hs (hw i).le).trans ((Nat.le_ceil _).trans ?_)
  exact_mod_cast (show ⌈(N:ℝ) * w i⌉₊ ≤ m i by unfold m;omega)

theorem strict (h : Original) (hr : 1 ≤ r) (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ)
    (hi : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) (ht : ∑ i, w i < 1) :
    Selects A w := by
  classical
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra hn
    have hz : A *ᵥ (1 : Fin r → ℝ) = A *ᵥ 0 := funext fun i => (hn ⟨i⟩).elim
    exact one_ne_zero (show (1:ℝ) = 0 from congrFun (hi hz) ⟨0,hr⟩)
  obtain ⟨m,hm,hc⟩ := counts r w hw ht
  let κ := Σ i, Fin (m i)
  let n := Fintype.card κ
  let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let f := fun j => (e j).1
  have hn : n = ∑ i, m i := by simp [n,κ,Fintype.card_sigma]
  have hl : r < n := by
    rw [hn]
    exact (hm i₀).trans_le (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hf : Function.Surjective f := by
    intro i
    refine ⟨e.symm ⟨i,⟨0,by have := hm i;omega⟩⟩,?_⟩
    simp [f]
  let B : Frame n r := A.submatrix f id
  have hb : Function.Injective B.mulVec := by
    intro x y hxy
    refine hi (funext fun i => ?_)
    obtain ⟨j,rfl⟩ := hf i
    exact congrFun hxy j
  obtain ⟨σ,hs,hq⟩ := uniform (h n r hr hl) B hb
  have hu : Function.Injective (f ∘ σ) := by
    intro i j hij
    apply hs
    exact congrArg A hij
  refine ⟨univ.image (f ∘ σ), by rw [card_image_of_injective _ hu,card_univ,Fintype.card_fin],
    fun x => ?_⟩
  rw [sum_image hu.injOn]
  have he : sq (B *ᵥ x) = ∑ i, (m i:ℝ) * ((A *ᵥ x) i)^2 := by
    have h₁ : sq (B *ᵥ x) = ∑ a : κ, ((A *ᵥ x) a.1)^2 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [h₁,Fintype.sum_sigma]
    simp
  have hcard : (n:ℝ) = ∑ j, (m j:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (show 0 < n by omega) : (0:ℝ) < n)
  refine le_trans ?_ (hq x)
  rw [he,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,hcard]
  exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

end RA18.Weight
