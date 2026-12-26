module

public import TensorFrontiers.TR19.Menu.Attainment
public import TensorFrontiers.TR19.Menu.Correlation
public import TensorFrontiers.TR19.Menu.Infinite

/-!
# Exact budgets through the ambient dimension

For a budget smaller than the number of tensor entries the worst error
is one. At the dimension itself the coordinate lines are optimal, with
worst distance equal to the square root of `1 - 1/N`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Menu

open StructureCompetition Module
open scoped RealInnerProductSpace

variable {d : ℕ} (n : Fin d → ℕ)

/-- Number of real entries, also the dimension of the target space. -/
def size : ℕ := ∏ i, n i

theorem card_index : Fintype.card (Index n) = size n := by
  simp [Index, Fintype.card_pi, size]

theorem finrank_space : finrank ℝ (Space n) = size n := by
  rw [finrank_euclideanSpace, card_index]

theorem size_pos (hn : ∀ i, 0 < n i) : 0 < size n :=
  Finset.prod_pos fun i _ => hn i

/-- The product of one coordinate vector in each mode. -/
def coordinate (a : Index n) : Direction n :=
  ⟨fun i j => if j = a i then 1 else 0, by intro i; simp⟩

theorem inner_coordinate (T : Space n) (a : Index n) :
    ⟪T,atom n (coordinate n a)⟫ = T.ofLp a := by
  rw [inner_atom, contract, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [coordinate]
  · intro b _ hba
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hba
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [coordinate, hi]))

private theorem large_coordinate (hn : ∀ i, 0 < n i) {T : Space n} (hT : T ∈ K n) :
    ∃ a, 1 / (size n : ℝ) ≤ T.ofLp a ^ 2 := by
  have hpos := size_pos n hn
  have hne : (Finset.univ : Finset (Index n)).Nonempty :=
    ⟨fun i => ⟨0,hn i⟩,Finset.mem_univ _⟩
  obtain ⟨a,-,ha⟩ := Finset.exists_max_image _ (fun i => T.ofLp i ^ 2) hne
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i hi => ha i hi)
  rw [Finset.sum_const, Finset.card_univ, card_index, nsmul_eq_mul] at hs
  refine ⟨a, (div_le_iff₀ (by positivity : (0 : ℝ) < size n)).mpr ?_⟩
  rw [mul_comm]
  exact ((mem_K n T).mp hT).symm.trans_le hs

variable (hn : ∀ i, 0 < n i)

include hn

/-- Until the ambient dimension, every fixed finite menu has a unit
orthogonal target. -/
theorem W_eq_one_of_lt_size (j : ℕ) (hj : 1 ≤ j) (hj' : j < size n) :
    W (S n) (K n) j = 1 := by
  apply le_antisymm (W_le_one n hn hj)
  obtain ⟨D,hD,hcard,heq⟩ := W_attained n hn j hj
  have hdim : Fintype.card D < finrank ℝ (Space n) := by
    rw [Fintype.card_coe, finrank_space]
    exact hcard.trans_lt hj'
  obtain ⟨T,hT,hzero⟩ := Correlation.orthogonal (fun x : D => atom n x.val) hdim
  have hm : T ∈ K n := by simpa [K] using hT
  rw [← heq]
  apply le_trans _ (menuPointErr_le_menuErr (S n) (K_compact n) D hD hm)
  apply Finset.le_inf'
  intro x hx
  have hz : ⟪T,atom n x⟫ = 0 := hzero ⟨x,hx⟩
  rw [strategy_error n hm, hz]
  simp

private theorem threshold_lower :
    Real.sqrt (1 - 1 / (size n : ℝ)) ≤ W (S n) (K n) (size n) := by
  obtain ⟨D,hD,hcard,heq⟩ := W_attained n hn (size n) (size_pos n hn)
  have hdim : Fintype.card D ≤ finrank ℝ (Space n) := by
    rw [Fintype.card_coe, finrank_space]
    exact hcard
  have hp : 0 < finrank ℝ (Space n) := by rw [finrank_space]; exact size_pos n hn
  obtain ⟨T,hT,hsmall⟩ :=
    Correlation.small (fun x : D => atom n x.val) (fun _ => atom_norm n _) hp hdim
  have hm : T ∈ K n := by simpa [K] using hT
  rw [← heq]
  apply le_trans _ (menuPointErr_le_menuErr (S n) (K_compact n) D hD hm)
  apply Finset.le_inf'
  intro x hx
  have h := hsmall ⟨x,hx⟩
  rw [finrank_space] at h
  rw [strategy_error n hm]
  exact Real.sqrt_le_sqrt (sub_le_sub_left h _)

/-- At exactly the ambient dimension, the menu of coordinate product
lines reaches the universal lower bound for arbitrary unit line generators. -/
theorem W_size :
    W (S n) (K n) (size n) = Real.sqrt (1 - 1 / (size n : ℝ)) := by
  classical
  refine le_antisymm ?_ (threshold_lower n hn)
  let D := Finset.univ.image (coordinate n)
  have hD : D.Nonempty := Finset.image_nonempty.mpr
    ⟨fun i => ⟨0,hn i⟩,Finset.mem_univ _⟩
  have hcard : D.card ≤ size n :=
    Finset.card_image_le.trans_eq ((Finset.card_univ).trans (card_index n))
  apply (W_le_menuErr (S n) (K_compact n) (K_nonempty n hn) D hD hcard).trans
  apply (menuErr_le_iff _ (K_nonempty n hn) D hD _ (K_compact n)).mpr
  intro T hT
  obtain ⟨a,ha⟩ := large_coordinate n hn hT
  have hmem : coordinate n a ∈ D := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  apply (Finset.inf'_le (fun x => strategyErr (S n) x T) hmem).trans
  rw [strategy_error n hT, inner_coordinate]
  exact Real.sqrt_le_sqrt (sub_le_sub_left ha _)

end TensorFrontiers.TR19.Menu
