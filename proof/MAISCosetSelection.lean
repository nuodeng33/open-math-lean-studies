module

public import MAISDecay
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

/-!
# Two full-table permutation multiplication classifiers

The rectangle neurons use the logits of `MAIS.Decay.networkLogits`.
The error-coordinate formulas, classification margins, and finite balance checks
are independent of any assertions about trajectories or local attraction.
-/

open scoped BigOperators

namespace MAIS.CosetSelection

abbrev S5 := Equiv.Perm (Fin 5)

def error (a b c : S5) : S5 := a⁻¹ * c * b⁻¹

@[simp] theorem error_correct (a b : S5) : error a b (a * b) = 1 := by
  simp [error, ← mul_assoc]

theorem error_ne_one {a b c : S5} (hc : c ≠ a * b) : error a b c ≠ 1 := by
  intro h
  apply hc
  have he : a * error a b c * b = c := by simp [error, mul_assoc]
  rw [h, mul_one] at he
  exact he.symm

def even (s : S5) : Prop := Equiv.Perm.sign s = 1

instance (s : S5) : Decidable (even s) := by unfold even; infer_instance

@[simp] theorem even_one : even 1 := by simp [even]

def fixedCount (I : Finset (Fin 5)) (s : S5) : ℕ := (I.filter fun i => s i = i).card
def firstFour : Finset (Fin 5) := {0, 1, 2, 3}

private theorem four_fixed_le (s : S5) (hs : s ≠ 1) : fixedCount firstFour s ≤ 3 := by
  have hm : ∃ i ∈ firstFour, s i ≠ i := by
    by_contra! h
    apply hs
    have hlast : s 4 = 4 := by
      have he : s (s 4) = s 4 := by
        by_cases h4 : s 4 = 4
        · exact congrArg s h4
        · have hm4 : ∀ x : Fin 5, x ≠ 4 → x ∈ firstFour := by decide
          exact h _ (hm4 _ h4)
      exact s.injective he
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h 0 (by decide)
    · exact h 1 (by decide)
    · exact h 2 (by decide)
    · exact h 3 (by decide)
    · exact hlast
  obtain ⟨i, hi, hsi⟩ := hm
  have hlt : fixedCount firstFour s < firstFour.card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun he => by
        have hm := (congrArg (fun F : Finset (Fin 5) => i ∈ F) he).mpr hi
        exact hsi (Finset.mem_filter.mp hm).2⟩
  have hc : firstFour.card = 4 := by decide
  omega

private theorem five_fixed_le (s : S5) (hs : s ≠ 1) :
    fixedCount Finset.univ s ≤ 3 := by
  have hm : ∃ i, s i ≠ i := by
    by_contra! h
    exact hs (Equiv.ext h)
  obtain ⟨i, hi⟩ := hm
  have hj : s (s i) ≠ s i := fun h => hi (s.injective h)
  have hsub : (Finset.univ.filter fun j => s j = j) ⊆ Finset.univ \ {i, s i} := by
    intro j hj'
    have hjf := (Finset.mem_filter.mp hj').2
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and]
    rintro (rfl | rfl)
    · exact hi hjf
    · exact hj hjf
  have hcard : (Finset.univ \ {i, s i} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_insert_of_notMem (by simpa using hi.symm)]
    simp
  exact hcard ▸ Finset.card_le_card hsub

/-- The centered score along the point stabilizers in `I`. -/
noncomputable def pointScore (I : Finset (Fin 5)) (t : ℝ) (s : S5) : ℝ :=
  t * (fixedCount I s - (I.card : ℝ) / 5)

/-- The centered parity score. -/
noncomputable def parityScore (b : ℝ) (s : S5) : ℝ := b * ((if even s then 1 else 0) - 1 / 2)

/-- Five point families lose at least two boosts for every incorrect product. -/
theorem five_point_margin {t : ℝ} (ht : 0 < t) (a b c : S5) (hc : c ≠ a * b) :
    2 * t ≤ pointScore Finset.univ t (error a b (a * b)) -
      pointScore Finset.univ t (error a b c) := by
  have h : (fixedCount Finset.univ (error a b c) : ℝ) ≤ 3 := by
    exact_mod_cast five_fixed_le _ (error_ne_one hc)
  have hf : fixedCount Finset.univ 1 = 5 := by simp [fixedCount]
  simp [error_correct, pointScore, hf]
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr h)]

/-- With four marked points, every wrong product loses a point boost and
cannot gain a parity boost. -/
theorem four_point_parity_margin {t k : ℝ} (ht : 0 < t) (hk : 0 ≤ k)
    (a b c : S5) (hc : c ≠ a * b) :
    t ≤ (pointScore firstFour t (error a b (a * b)) + parityScore k (error a b (a * b))) -
      (pointScore firstFour t (error a b c) + parityScore k (error a b c)) := by
  have h : (fixedCount firstFour (error a b c) : ℝ) ≤ 3 := by
    exact_mod_cast four_fixed_le _ (error_ne_one hc)
  have hp : t ≤ pointScore firstFour t 1 - pointScore firstFour t (error a b c) := by
    have hc4 : firstFour.card = 4 := by decide
    have hf : fixedCount firstFour 1 = 4 := by simpa [fixedCount] using hc4
    unfold pointScore
    rw [hf, hc4]
    norm_num
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr h)]
  have he : parityScore k (error a b c) ≤ parityScore k 1 := by
    by_cases hh : even (error a b c)
    · simp [parityScore, hh]
    · simp [parityScore, hh]; linarith
  simp only [error_correct]
  linarith

noncomputable section

/-- A tile has a single ReLU with input values `±h`. -/
def tileInput {G X : Type*} [DecidableEq X] (h : ℝ) (f : G → X) (x : X) (a : G) : ℝ :=
  if f a = x then h else -h

/-- Output weights for a tile, with boost `k` and centering offset `q`. -/
def tileOutput {G X : Type*} [DecidableEq X] (h k q : ℝ) (f : G → X → X)
    (xy : X × X) (c : G) : ℝ :=
  k / (2 * h) * ((if f c xy.2 = xy.1 then 1 else 0) - q)

theorem tile_gate {G X : Type*} [DecidableEq X] {h : ℝ} (hh : 0 < h)
    (f g : G → X) (x y : X) (a b : G) :
    max 0 (tileInput h f x a + tileInput h g y b) =
      if f a = x ∧ g b = y then 2 * h else 0 := by
  by_cases hx : f a = x <;> by_cases hy : g b = y
  · have hp : 0 ≤ h + h := by linarith
    simp [tileInput, hx, hy, max_eq_right hp]
    ring
  · simp [tileInput, hx, hy]
  · simp [tileInput, hx, hy]
  · have hn : -h + -h ≤ 0 := by linarith
    simp [tileInput, hx, hy, max_eq_left hn]

theorem tiled_logits {G X : Type*} [Fintype X] [DecidableEq X] {h : ℝ} (hh : 0 < h)
    (k q : ℝ) (f g : G → X) (o : G → X → X) (a b c : G) :
    Decay.networkLogits (fun xy : X × X => tileInput h f xy.1)
      (fun xy => tileInput h g xy.2) (tileOutput h k q o) a b c =
        k * ((if o c (g b) = f a then 1 else 0) - q) := by
  classical
  unfold Decay.networkLogits
  conv_lhs => enter [2, xy]; rw [tile_gate hh]
  simp only [mul_ite, mul_zero]
  simp_rw [← Prod.mk.injEq, eq_comm (a := (f a, g b))]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  unfold tileOutput
  field_simp

abbrev PointTiles (I : Type*) := I × (Fin 5 × Fin 5)

def pointU {I : Type*} (mark : I → Fin 5) (j : PointTiles I) : S5 → ℝ :=
  tileInput 1 (fun a : S5 => a (mark j.1)) j.2.1

def pointV {I : Type*} (mark : I → Fin 5) (j : PointTiles I) : S5 → ℝ :=
  tileInput 1 (fun b : S5 => b⁻¹ (mark j.1)) j.2.2

def pointW {I : Type*} (t : ℝ) (j : PointTiles I) : S5 → ℝ :=
  tileOutput 1 t (1 / 5) (fun c : S5 => c) j.2

private theorem fixed_error_iff (a b c : S5) (i : Fin 5) :
    error a b c i = i ↔ c (b⁻¹ i) = a i := by
  change a.symm (c (b.symm i)) = i ↔ c (b.symm i) = a i
  exact a.symm_apply_eq

private theorem point_logits {I : Type*} [Fintype I] (mark : I ↪ Fin 5)
    (t : ℝ) (a b c : S5) :
    Decay.networkLogits (pointU mark) (pointV mark) (pointW t) a b c =
      pointScore (Finset.univ.map mark) t (error a b c) := by
  classical
  unfold Decay.networkLogits
  rw [Fintype.sum_prod_type]
  simp only [pointU, pointV, pointW]
  have h (i : I) :
      (∑ xy : Fin 5 × Fin 5,
        tileOutput 1 t (1 / 5) (fun c : S5 => c) xy c *
          max 0 (tileInput 1 (fun a : S5 => a (mark i)) xy.1 a +
            tileInput 1 (fun b : S5 => b⁻¹ (mark i)) xy.2 b)) =
      t * ((if error a b c (mark i) = mark i then 1 else 0) - 1 / 5) := by
    simpa only [fixed_error_iff, Decay.networkLogits] using tiled_logits (by norm_num) _ _ _ _ _ _ _ _
  simp_rw [h]
  unfold pointScore fixedCount
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Finset.card_map]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  · simp [Finset.filter_map, Function.comp_def]
  · ring

instance finiteIntegerUnitsPalomar : Fintype ℤˣ where
  elems := {1, -1}
  complete x := by obtain rfl | rfl := Int.units_eq_one_or x <;> simp

abbrev ParityTiles := ℤˣ × ℤˣ

def parityU (j : ParityTiles) : S5 → ℝ := tileInput 1 Equiv.Perm.sign j.1
def parityV (j : ParityTiles) : S5 → ℝ := tileInput 1 (fun b => (Equiv.Perm.sign b)⁻¹) j.2
def parityW (k : ℝ) (j : ParityTiles) : S5 → ℝ :=
  tileOutput 1 k (1 / 2) (fun c q => Equiv.Perm.sign c * q) j

private theorem parity_logits (k : ℝ) (a b c : S5) :
    Decay.networkLogits parityU parityV (parityW k) a b c = parityScore k (error a b c) := by
  unfold parityU parityV parityW
  rw [tiled_logits (by norm_num)]
  unfold parityScore
  have h : even (error a b c) ↔ Equiv.Perm.sign c * (Equiv.Perm.sign b)⁻¹ =
      Equiv.Perm.sign a := by
    simp only [even, error, map_mul, map_inv]
    rw [mul_assoc, inv_mul_eq_one, eq_comm]
  simp [h]

def firstFourEmbedding : Fin 4 ↪ Fin 5 :=
  ⟨fun i => i.castLE (by decide), fun _ _ h => Fin.ext (congrArg (fun j : Fin 5 => j.val) h)⟩

private theorem firstFour_embedding : Finset.univ.map firstFourEmbedding = firstFour := by decide

abbrev FiveCells := PointTiles (Fin 5)
abbrev FourParityCells := PointTiles (Fin 4) ⊕ ParityTiles

def fiveU : FiveCells → S5 → ℝ := pointU (Function.Embedding.refl _)
def fiveV : FiveCells → S5 → ℝ := pointV (Function.Embedding.refl _)
def fiveW (t : ℝ) : FiveCells → S5 → ℝ := pointW t

def fourParityU : FourParityCells → S5 → ℝ := Sum.elim (pointU firstFourEmbedding) parityU
def fourParityV : FourParityCells → S5 → ℝ := Sum.elim (pointV firstFourEmbedding) parityV
def fourParityW (t k : ℝ) : FourParityCells → S5 → ℝ := Sum.elim (pointW t) (parityW k)

theorem five_relu_logits (t : ℝ) (a b c : S5) :
    Decay.networkLogits fiveU fiveV (fiveW t) a b c = pointScore Finset.univ t (error a b c) := by
  simpa [fiveU, fiveV, fiveW] using point_logits (Function.Embedding.refl _) t a b c

theorem four_parity_relu_logits (t k : ℝ) (a b c : S5) :
    Decay.networkLogits fourParityU fourParityV (fourParityW t k) a b c =
      pointScore firstFour t (error a b c) + parityScore k (error a b c) := by
  unfold Decay.networkLogits fourParityU fourParityV fourParityW
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  change Decay.networkLogits (pointU firstFourEmbedding) (pointV firstFourEmbedding)
      (pointW t) a b c + Decay.networkLogits parityU parityV (parityW k) a b c = _
  rw [point_logits, parity_logits, firstFour_embedding]

/-- Each concrete ReLU circuit has the stated width and gives a unique correct
label on every input under the stated positive boosts. -/
theorem s5_circuit_margins {t k : ℝ} (ht : 0 < t) (hk : 0 ≤ k) :
    (Fintype.card FiveCells = 125 ∧ Fintype.card FourParityCells = 104) ∧
    ∀ a b c : S5, c ≠ a * b →
      0 < 2 * t ∧
      2 * t ≤ Decay.networkLogits fiveU fiveV (fiveW t) a b (a * b) -
        Decay.networkLogits fiveU fiveV (fiveW t) a b c ∧
      0 < t ∧
      t ≤ Decay.networkLogits fourParityU fourParityV (fourParityW t k) a b (a * b) -
        Decay.networkLogits fourParityU fourParityV (fourParityW t k) a b c := by
  have hUnits : Fintype.card ℤˣ = 2 := by rfl
  refine ⟨⟨by norm_num, by simp [hUnits]⟩, fun a b c hc => ⟨by positivity, ?_, ht, ?_⟩⟩
  · simpa only [five_relu_logits] using five_point_margin ht a b c hc
  · simpa only [four_parity_relu_logits] using four_point_parity_margin ht hk a b c hc

section Replication

variable {G J : Type*} [Fintype J] [DecidableEq J]

/-- Replace one cell by `n + 1` copies with the same input weights and
divide its output weights evenly. -/
def replicateOutput (w : J → G → ℝ) (j : J) (n : ℕ) : J ⊕ Fin n → G → ℝ :=
  Sum.elim (fun i c => if i = j then w i c / ((n : ℝ) + 1) else w i c)
    (fun _ c => w j c / ((n : ℝ) + 1))

theorem replicated_logits (u v w : J → G → ℝ) (j : J) (n : ℕ) (a b c : G) :
    Decay.networkLogits (Sum.elim u (fun _ : Fin n => u j))
      (Sum.elim v (fun _ : Fin n => v j)) (replicateOutput w j n) a b c =
        Decay.networkLogits u v w a b c := by
  unfold Decay.networkLogits replicateOutput
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h (i : J) :
      (if i = j then w i c / ((n : ℝ) + 1) else w i c) * max 0 (u i a + v i b) =
        w i c * max 0 (u i a + v i b) -
          if i = j then (n : ℝ) * (w i c / ((n : ℝ) + 1) * max 0 (u i a + v i b)) else 0 := by
    split_ifs with hij
    · field_simp
      ring
    · ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Replication

private theorem point_cells_live {I : Type*} (mark : I → Fin 5) (j : PointTiles I) :
    ∃ a b, 0 < pointU mark j a + pointV mark j b := by
  refine ⟨Equiv.swap (mark j.1) j.2.1, Equiv.swap (mark j.1) j.2.2, ?_⟩
  simp [pointU, pointV, tileInput, Equiv.Perm.inv_def, Equiv.symm_swap]

theorem sign_surjective : Function.Surjective (Equiv.Perm.sign : S5 → ℤˣ) := by
  intro x
  obtain rfl | rfl := Int.units_eq_one_or x
  · exact ⟨1, Equiv.Perm.sign_one⟩
  · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩

private theorem parity_cells_live (j : ParityTiles) :
    ∃ a b, 0 < parityU j a + parityV j b := by
  obtain ⟨a, ha⟩ := sign_surjective j.1
  obtain ⟨b, hb⟩ := sign_surjective j.2⁻¹
  exact ⟨a, b, by simp [parityU, parityV, tileInput, ha, hb]⟩

/-- Both circuits fit width 128 by replicating one rectangle at each width.
Every slot has a positive activation on some input. -/
theorem s5_width128_circuits (t k : ℝ) :
    ∃ u₅ v₅ w₅ u₄ v₄ w₄ : Fin 128 → S5 → ℝ,
    (∀ i, ∃ a b, 0 < u₅ i a + v₅ i b) ∧
    (∀ i, ∃ a b, 0 < u₄ i a + v₄ i b) ∧
    ∀ a b c,
      Decay.networkLogits u₅ v₅ w₅ a b c = pointScore Finset.univ t (error a b c) ∧
      Decay.networkLogits u₄ v₄ w₄ a b c =
        pointScore firstFour t (error a b c) + parityScore k (error a b c) := by
  classical
  let j₅ : FiveCells := (0, 0, 0)
  let j₄ : FourParityCells := Sum.inl (0, 0, 0)
  have hUnits : Fintype.card ℤˣ = 2 := by rfl
  let e₅ : Fin 128 ≃ FiveCells ⊕ Fin 3 := Fintype.equivOfCardEq (by simp)
  let e₄ : Fin 128 ≃ FourParityCells ⊕ Fin 24 :=
    Fintype.equivOfCardEq (by simp [hUnits])
  let u₅ := Sum.elim fiveU (fun _ : Fin 3 => fiveU j₅)
  let v₅ := Sum.elim fiveV (fun _ : Fin 3 => fiveV j₅)
  let w₅ := replicateOutput (fiveW t) j₅ 3
  let u₄ := Sum.elim fourParityU (fun _ : Fin 24 => fourParityU j₄)
  let v₄ := Sum.elim fourParityV (fun _ : Fin 24 => fourParityV j₄)
  let w₄ := replicateOutput (fourParityW t k) j₄ 24
  refine ⟨u₅ ∘ e₅, v₅ ∘ e₅, w₅ ∘ e₅, u₄ ∘ e₄, v₄ ∘ e₄, w₄ ∘ e₄, ?_, ?_, ?_⟩
  · intro i
    dsimp only [Function.comp_apply, u₅, v₅]
    cases e₅ i with
    | inl j => exact point_cells_live (Function.Embedding.refl _) j
    | inr j => exact point_cells_live (Function.Embedding.refl _) j₅
  · intro i
    dsimp only [Function.comp_apply, u₄, v₄]
    cases e₄ i with
    | inl j =>
      cases j with
      | inl j => exact point_cells_live firstFourEmbedding j
      | inr j => exact parity_cells_live j
    | inr j => exact point_cells_live firstFourEmbedding (0, 0, 0)
  · intro a b c
    have h₅ : Decay.networkLogits (u₅ ∘ e₅) (v₅ ∘ e₅) (w₅ ∘ e₅) a b c =
        Decay.networkLogits u₅ v₅ w₅ a b c := by
      unfold Decay.networkLogits
      exact Equiv.sum_comp e₅ (fun i => w₅ i c * max 0 (u₅ i a + v₅ i b))
    have h₄ : Decay.networkLogits (u₄ ∘ e₄) (v₄ ∘ e₄) (w₄ ∘ e₄) a b c =
        Decay.networkLogits u₄ v₄ w₄ a b c := by
      unfold Decay.networkLogits
      exact Equiv.sum_comp e₄ (fun i => w₄ i c * max 0 (u₄ i a + v₄ i b))
    constructor
    · rw [h₅]
      exact (replicated_logits fiveU fiveV (fiveW t) j₅ 3 a b c).trans (five_relu_logits t a b c)
    · rw [h₄]
      exact (replicated_logits fourParityU fourParityV (fourParityW t k) j₄ 24 a b c).trans
        (four_parity_relu_logits t k a b c)

end

/-- The computable finset of all 120 actual permutations. -/
def permutations : Finset S5 := @Finset.univ S5 fintypePerm

def kappa : ℚ := 5265 / 84938

def fiveWeight (x y : ℕ) (s : S5) : ℕ :=
  x ^ fixedCount Finset.univ s * y ^ (5 - fixedCount Finset.univ s)

def fourParityWeight (s : S5) : ℕ :=
  2 ^ fixedCount firstFour s * (if even s then 568 else 81)

def totalWeight (w : S5 → ℕ) : ℕ := ∑ s ∈ permutations, w s

def pointWeight (w : S5 → ℕ) (i j : Fin 5) : ℕ :=
  ∑ s ∈ permutations, if s i = j then w s else 0

def reversePointWeight (w : S5 → ℕ) (i j : Fin 5) : ℕ :=
  ∑ s ∈ permutations, if s⁻¹ i = j then w s else 0

def evenWeight (w : S5 → ℕ) : ℕ :=
  ∑ s ∈ permutations, if even s then w s else 0

def mass (x total : ℕ) : ℚ := (x : ℚ) / total

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- Exact endpoints for the positive point boost, clearing denominators at 9/5. -/
theorem five_balance_endpoints :
    totalWeight (fiveWeight 9 5) = 834424 ∧ totalWeight (fiveWeight 2 1) = 326 ∧
    (∀ i : Fin 5, pointWeight (fiveWeight 9 5) i i = 300024 ∧
      pointWeight (fiveWeight 2 1) i i = 130) ∧
    (37503 / 104303 : ℚ) < 1 - 10 * kappa ∧ 1 - 10 * kappa < 65 / 163 := by
  refine ⟨by decide, by decide, by decide, by norm_num [kappa], by norm_num [kappa]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- Exact four-point/parity softmax balance and strictly positive slack for
every wrong left or right point coset. The weights have common scaling 81. -/
theorem four_parity_balance :
    totalWeight fourParityWeight = 84938 ∧
    (∀ i : Fin 4, pointWeight fourParityWeight (firstFourEmbedding i) (firstFourEmbedding i) =
        32288) ∧
    evenWeight fourParityWeight = 74408 ∧
    1 - mass 32288 84938 = 10 * kappa ∧ 1 - mass 74408 84938 = 2 * kappa ∧
    (∀ (i : Fin 4) (j : Fin 5), j ≠ firstFourEmbedding i →
      12331 ≤ pointWeight fourParityWeight (firstFourEmbedding i) j ∧
      12331 ≤ reversePointWeight fourParityWeight (firstFourEmbedding i) j) ∧
    2 * kappa < mass 12331 84938 ∧ kappa < 2 * kappa := by
  refine ⟨by decide, by decide, by decide, by norm_num [kappa, mass],
    by norm_num [kappa, mass], by decide, by norm_num [kappa, mass], by norm_num [kappa]⟩

/-- Fixed-point statistics are used as exponents in the five-point tilt. -/
def fixedExponent (s : S5) : Fin 6 :=
  ⟨fixedCount Finset.univ s, Nat.lt_succ_of_le (by
    simpa [fixedCount] using Finset.card_filter_le (s := (Finset.univ : Finset (Fin 5)))
      (p := fun i => s i = i))⟩

def fixedHistogram (set : Finset S5) (n : Fin 6) : ℕ :=
  (set.filter (fun s => fixedExponent s = n)).card

def pointSet (i : Fin 5) : Finset S5 := permutations.filter (fun s => s i = i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem fixed_histogram :
    (∀ n : Fin 6, fixedHistogram permutations n = ![44, 45, 20, 10, 0, 1] n) ∧
    ∀ (i : Fin 5) (n : Fin 6), fixedHistogram (pointSet i) n = ![0, 9, 8, 6, 0, 1] n := by
  decide

noncomputable section

def fiveTilt (set : Finset S5) (z : ℝ) : ℝ :=
  ∑ s ∈ set, z ^ fixedCount Finset.univ s

private theorem fiveTilt_eq_histogram (set : Finset S5) (z : ℝ) :
    fiveTilt set z = ∑ n : Fin 6, (fixedHistogram set n : ℝ) * z ^ n.val := by
  unfold fiveTilt
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := set) (t := Finset.univ) (g := fixedExponent) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro n _
  calc
    _ = ∑ s ∈ set.filter (fun s => fixedExponent s = n), z ^ n.val := by
      apply Finset.sum_congr rfl
      intro s hs
      have h := congrArg Fin.val (Finset.mem_filter.mp hs).2
      exact congrArg (fun k : ℕ => z ^ k) h
    _ = _ := by simp [fixedHistogram]

private theorem fiveTilt_polynomials (z : ℝ) (i : Fin 5) :
    fiveTilt permutations z = 44 + 45 * z + 20 * z ^ 2 + 10 * z ^ 3 + z ^ 5 ∧
    fiveTilt (pointSet i) z = 9 * z + 8 * z ^ 2 + 6 * z ^ 3 + z ^ 5 := by
  constructor
  · rw [fiveTilt_eq_histogram]
    simp_rw [fixed_histogram.1]
    simp [Fin.sum_univ_succ]
    ring
  · rw [fiveTilt_eq_histogram]
    simp_rw [fixed_histogram.2]
    simp [Fin.sum_univ_succ]
    ring

/-- A point boost in the certified interval balances every point stabilizer
at the common decay. Here `z = exp t`; the weight of `s` is `z ^ R₅(s)`. -/
theorem five_balanced_boost :
    ∃ t : ℝ, Real.log (9 / 5) < t ∧ t < Real.log 2 ∧
      ∀ i : Fin 5,
        1 - fiveTilt (pointSet i) (Real.exp t) / fiveTilt permutations (Real.exp t) =
          10 * (5265 / 84938 : ℝ) := by
  let target : ℝ := 1 - 10 * (5265 / 84938 : ℝ)
  let f : ℝ → ℝ := fun z => fiveTilt (pointSet 0) z - target * fiveTilt permutations z
  have hcontinuous : Continuous f := by
    unfold f fiveTilt
    fun_prop
  have hl : f (9 / 5) < 0 := by
    dsimp only [f, target]
    rw [(fiveTilt_polynomials _ 0).1, (fiveTilt_polynomials _ 0).2]
    norm_num
  have hu : 0 < f 2 := by
    dsimp only [f, target]
    rw [(fiveTilt_polynomials _ 0).1, (fiveTilt_polynomials _ 0).2]
    norm_num
  obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc (by norm_num : (9 / 5 : ℝ) ≤ 2)
    hcontinuous.continuousOn (show (0 : ℝ) ∈ Set.Icc (f (9 / 5)) (f 2) from ⟨hl.le, hu.le⟩)
  have hzl : (9 / 5 : ℝ) < z := by
    exact lt_of_le_of_ne hz.1 (fun h => ne_of_lt hl (h ▸ hzero))
  have hzu : z < 2 := by
    exact lt_of_le_of_ne hz.2 (fun h => ne_of_gt hu (h ▸ hzero))
  have hzpos : 0 < z := by linarith
  have htotal : 0 < fiveTilt permutations z := by
    rw [(fiveTilt_polynomials z 0).1]
    positivity
  refine ⟨Real.log z, Real.log_lt_log (by norm_num) hzl, Real.log_lt_log hzpos hzu, fun i => ?_⟩
  rw [Real.exp_log hzpos]
  have hi : fiveTilt (pointSet i) z = fiveTilt (pointSet 0) z := by
    rw [(fiveTilt_polynomials z i).2, (fiveTilt_polynomials z 0).2]
  rw [hi]
  have hf : fiveTilt (pointSet 0) z / fiveTilt permutations z = target := by
    apply (div_eq_iff htotal.ne').mpr
    exact sub_eq_zero.mp hzero
  rw [hf]
  dsimp [target]
  ring

/-- The four-point/parity integer weights are proportional to the corresponding
exponentiated logit scores before the common centering offset. -/
theorem four_parity_weights_eq_exp (s : S5) :
    (fourParityWeight s : ℝ) = 81 * Real.exp
      ((fixedCount firstFour s : ℝ) * Real.log 2 +
        if even s then Real.log (568 / 81) else 0) := by
  unfold fourParityWeight
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  by_cases h : even s
  · simp only [h, if_true, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.exp_log (by norm_num : (0 : ℝ) < 568 / 81)]
    ring
  · simp [h]
    ring

end

/-- At the boosts selected by the common-decay construction, both width-128
networks have every detector live and strictly classify the full product table. -/
theorem s5_common_decay_classification :
    ∃ t : ℝ, Real.log (9 / 5) < t ∧ t < Real.log 2 ∧
    (∀ i : Fin 5,
      1 - fiveTilt (pointSet i) (Real.exp t) / fiveTilt permutations (Real.exp t) =
        10 * (5265 / 84938 : ℝ)) ∧
    ∃ u₅ v₅ w₅ u₄ v₄ w₄ : Fin 128 → S5 → ℝ,
      (∀ i, ∃ a b, 0 < u₅ i a + v₅ i b) ∧
      (∀ i, ∃ a b, 0 < u₄ i a + v₄ i b) ∧
      (∀ a b c,
        Decay.networkLogits u₅ v₅ w₅ a b c = pointScore Finset.univ t (error a b c) ∧
        Decay.networkLogits u₄ v₄ w₄ a b c =
          pointScore firstFour (Real.log 2) (error a b c) +
            parityScore (Real.log (568 / 81)) (error a b c)) ∧
      ∀ a b c : S5, c ≠ a * b →
        2 * Real.log (9 / 5) <
          Decay.networkLogits u₅ v₅ w₅ a b (a * b) - Decay.networkLogits u₅ v₅ w₅ a b c ∧
        Real.log 2 ≤
          Decay.networkLogits u₄ v₄ w₄ a b (a * b) - Decay.networkLogits u₄ v₄ w₄ a b c := by
  obtain ⟨t, htl, htu, hbalance⟩ := five_balanced_boost
  obtain ⟨u₅, v₅, w₅, u₄, v₄, w₄, hl₅, hl₄, hlogits⟩ :=
    s5_width128_circuits t 0
  obtain ⟨u₅', v₅', w₅', u₄', v₄', w₄', hl₅', hl₄', hlogits'⟩ :=
    s5_width128_circuits (Real.log 2) (Real.log (568 / 81))
  have ht : 0 < t := (Real.log_pos (by norm_num : (1 : ℝ) < 9 / 5)).trans htl
  have ht₄ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk₄ : 0 ≤ Real.log (568 / 81) := (Real.log_pos (by norm_num)).le
  refine ⟨t, htl, htu, hbalance, u₅, v₅, w₅, u₄', v₄', w₄', hl₅, hl₄',
    fun a b c => ⟨(hlogits a b c).1, (hlogits' a b c).2⟩, fun a b c hc => ?_⟩
  rw [(hlogits a b (a * b)).1, (hlogits a b c).1,
    (hlogits' a b (a * b)).2, (hlogits' a b c).2]
  exact ⟨(by linarith : 2 * Real.log (9 / 5) < 2 * t).trans_le (five_point_margin ht a b c hc),
    four_point_parity_margin ht₄ hk₄ a b c hc⟩

#print axioms five_relu_logits
#print axioms four_parity_relu_logits
#print axioms s5_circuit_margins
#print axioms s5_width128_circuits
#print axioms five_balance_endpoints
#print axioms four_parity_balance
#print axioms fixed_histogram
#print axioms five_balanced_boost
#print axioms four_parity_weights_eq_exp
#print axioms s5_common_decay_classification

end MAIS.CosetSelection








