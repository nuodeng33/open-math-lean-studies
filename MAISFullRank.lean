module

public import MAISAlignmentFrontier
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! Clipped projections, Proposition 4. Full 17-dimensional topology;
no parameters are frozen in either local-minimum assertion. -/
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace MAIS.AlignmentFrontier.FullRank
noncomputable section

abbrev X := Fin 3 → ℝ
abbrev Y := Fin 2 → ℝ
abbrev Weights := (Fin 2 → X) × Y × (Fin 3 → Y) × X

def params (p : Weights) : Parameters 3 2 := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
def loss (s : ℝ) (p : Weights) : ℝ := populationLoss s (params p)
def W (p : Weights) : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of p.1
def V (p : Weights) : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of p.2.2.1
def full (p : Weights) := (W p).rank = 2 ∧ (V p).rank = 2

def A (b : ℝ) : Weights :=
  (![![1,0,0], ![0,1,0]], ![1,1], ![![1,0], ![0,1], ![0,0]], ![-1,-1,b])

def B (b : ℝ) : Weights :=
  (![![0,1,1], ![0,0,1]], ![1,1], ![![0,0], ![1,-1], ![0,1]], ![b,0,-1])

@[local simp] private theorem cons2 {α : Type} (x : α) (v : Fin 2 → α) :
    Matrix.vecCons x v (2 : Fin 3) = v 1 := rfl

theorem ranks (p : Weights) (h : W p * V p = 1) : full p := by
  have h' := Matrix.rank_mul_le (W p) (V p)
  rw [h, Matrix.rank_one, Fintype.card_fin, le_min_iff] at h'
  exact ⟨le_antisymm (W p).rank_le_height h'.1, le_antisymm (V p).rank_le_width h'.2⟩

theorem rankA (b : ℝ) : full (A b) := by
  apply ranks
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [W, V, A, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]

theorem rankB (b : ℝ) : full (B b) := by
  apply ranks
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [W, V, B, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]

theorem alignA (b : ℝ) : monosemanticity (params (A b)) = 1 := by
  classical
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  · have h : Admissible 0 (params (A b)) := by
      intro j
      right
      fin_cases j
      · exact ⟨0, by norm_num [params, A, Fin.sum_univ_three]⟩
      · exact ⟨1, by norm_num [params, A, Fin.sum_univ_three]⟩
    simpa using (admissible_iff_monosemanticity le_rfl _).mp h

theorem alignB (b : ℝ) : monosemanticity (params (B b)) = 1 / 2 := by
  classical
  apply le_antisymm
  · let w := (params (B b)).encoder 0
    have hn : w ≠ 0 := by
      intro h
      have ht := congrFun h 1
      norm_num [w, params, B] at ht
    have hr : monosemanticity (params (B b)) ≤ rowAlignment w :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
        (fun j => rowAlignment ((params (B b)).encoder j)) (Finset.mem_univ 0)))
    apply hr.trans
    rw [rowAlignment, if_neg hn, show (∑ i, w i ^ 2) = 2 by
      norm_num [w, params, B, Fin.sum_univ_three]]
    gcongr
    apply Finset.max'_le
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    fin_cases i <;> norm_num [w, params, B]
  · have h : Admissible (1/2) (params (B b)) := by
      intro j
      right
      fin_cases j
      · exact ⟨1, by norm_num [params, B, Fin.sum_univ_three]⟩
      · exact ⟨2, by norm_num [params, B, Fin.sum_univ_three]⟩
    convert (admissible_iff_monosemanticity (by norm_num : (0:ℝ) ≤ 1/2) _).mp h using 1
    norm_num

theorem outA {b : ℝ} (hb : b ≤ 0) {x : X} (hx : x ∈ Icc 0 1) :
    reconstruct (params (A b)) x = ![x 0, x 1, 0] := by
  have h0 : 0 ≤ x 0 := hx.1 0
  have h1 : 0 ≤ x 1 := hx.1 1
  have ha : 0 ≤ x 0 + 1 := by linarith
  have hc : 0 ≤ x 1 + 1 := by linarith
  funext i
  fin_cases i <;> simp [reconstruct, hidden, params, A, relu, Fin.sum_univ_two,
    Fin.sum_univ_three, max_eq_right ha, max_eq_right hc, max_eq_left hb,
    max_eq_right h0, max_eq_right h1]

theorem outB {b : ℝ} (hb : b ≤ 0) {x : X} (hx : x ∈ Icc 0 1) :
    reconstruct (params (B b)) x = ![0, x 1, x 2] := by
  have h1 : 0 ≤ x 1 := hx.1 1
  have h2 : 0 ≤ x 2 := hx.1 2
  have ha : 0 ≤ x 1 + x 2 + 1 := by linarith
  have hc : 0 ≤ x 2 + 1 := by linarith
  have hd : x 1 + x 2 + 1 + (-1 + -x 2) = x 1 := by ring
  funext i
  fin_cases i <;> simp [reconstruct, hidden, params, B, relu, Fin.sum_univ_two,
    Fin.sum_univ_three, max_eq_right ha, max_eq_right hc, max_eq_left hb,
    max_eq_right h1, max_eq_right h2, hd]

def bound (p : Weights) (j : Fin 2) : ℝ :=
  relu ((∑ i, relu (p.1 j i)) + p.2.1 j)
def cap (p : Weights) (i : Fin 3) : ℝ :=
  (∑ j, relu (p.2.2.1 i j) * bound p j) + p.2.2.2 i

theorem continuous_cap (i : Fin 3) : Continuous (fun p => cap p i) := by
  unfold cap bound relu
  fun_prop

theorem gated {p : Weights} {x : X} (hx : x ∈ Icc 0 1) {i : Fin 3}
    (h : cap p i < 0) : reconstruct (params p) x i = 0 := by
  have hhidden (j : Fin 2) : hidden (params p) x j ≤ bound p j := by
    apply max_le_max le_rfl
    apply add_le_add_left
    apply Finset.sum_le_sum
    intro a _
    change p.1 j a * x a ≤ max 0 (p.1 j a)
    have hax : x a ≤ 1 := hx.2 a
    calc
      _ ≤ max 0 (p.1 j a) * x a :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (hx.1 a)
      _ ≤ max 0 (p.1 j a) * 1 :=
        mul_le_mul_of_nonneg_left hax (le_max_left _ _)
      _ = _ := mul_one _
  apply max_eq_left
  apply le_trans _ h.le
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul (le_max_right _ _) (hhidden j) (le_max_left _ _) (le_max_left _ _)

section Law
variable {s : ℝ} (hs : 0 < s) (hs' : s < 1)
include hs hs'

theorem moment (i : Fin 3) :
    (∫ x, x i ^ 2 ∂ inputLaw 3 s) = (1-s) / 3 := by
  rw [marginal_integral hs.le hs'.le i (f := fun t => t ^ 2) (by fun_prop)]
  have h := integral_constant_prediction hs.le hs'.le 0
  simp only [sub_zero] at h
  rw [h, variance]
  ring

theorem lossA {b : ℝ} (hb : b ≤ 0) : loss s (A b) = (1-s) / 3 := by
  rw [← moment hs hs' 2]
  apply integral_congr_ae
  filter_upwards [inputLaw_ae_unit 3 hs.le hs'.le] with x hx
  simp [squaredError, outA hb hx, Fin.sum_univ_three]

theorem lossB {b : ℝ} (hb : b ≤ 0) : loss s (B b) = (1-s) / 3 := by
  rw [← moment hs hs' 0]
  apply integral_congr_ae
  filter_upwards [inputLaw_ae_unit 3 hs.le hs'.le] with x hx
  simp [squaredError, outB hb hx, Fin.sum_univ_three]

theorem local_of_dead {p : Weights} (i : Fin 3) (hdead : cap p i < 0)
    (hl : loss s p = (1-s) / 3) : IsLocalMin (loss s) p := by
  have hn : {q | cap q i < 0} ∈ 𝓝 p :=
    (isOpen_lt (continuous_cap i) continuous_const).mem_nhds hdead
  refine Filter.Eventually.mono hn (fun q hq => ?_)
  change loss s p ≤ populationLoss s (params q)
  rw [hl, ← moment hs hs' i, loss_sum hs.le hs'.le]
  have he : (∫ x, x i ^ 2 ∂ inputLaw 3 s) =
      ∫ x, squaredError (params q) x i ∂ inputLaw 3 s := by
    apply integral_congr_ae
    filter_upwards [inputLaw_ae_unit 3 hs.le hs'.le] with x hx
    simp [squaredError, gated (p := q) hx (i := i) hq]
  rw [he]
  exact Finset.single_le_sum (f := fun j => ∫ x, squaredError (params q) x j ∂ inputLaw 3 s)
    (fun j _ => integral_nonneg (fun _ => sq_nonneg _)) (Finset.mem_univ i)

theorem minA : IsLocalMin (loss s) (A (-1)) :=
  local_of_dead hs hs' 2 (by norm_num [cap, A, relu, Fin.sum_univ_two]) (lossA hs hs' (by norm_num))

theorem minB : IsLocalMin (loss s) (B (-1)) :=
  local_of_dead hs hs' 0 (by norm_num [cap, B, relu, Fin.sum_univ_two]) (lossB hs hs' (by norm_num))

def separation (s : ℝ) (p q : Weights) : ℝ :=
  ∫ x, ∑ i, (reconstruct (params p) x i - reconstruct (params q) x i)^2 ∂ inputLaw 3 s

theorem distance :
    separation s (A (-1)) (B (-1)) = 2 * (1-s) / 3 := by
  have hi (i : Fin 3) : Integrable (fun x : X => x i ^ 2) (inputLaw 3 s) :=
    input_integrable hs.le hs'.le (by fun_prop)
  calc
    _ = ∫ x, x 0 ^ 2 + x 2 ^ 2 ∂ inputLaw 3 s := by
      apply integral_congr_ae
      filter_upwards [inputLaw_ae_unit 3 hs.le hs'.le] with x hx
      simp [outA (by norm_num : (-1:ℝ) ≤ 0) hx, outB (by norm_num : (-1:ℝ) ≤ 0) hx,
        Fin.sum_univ_three]
    _ = _ := by rw [integral_add (hi 0) (hi 2), moment hs hs', moment hs hs']; ring

/-- Every neighborhood contains a different weight vector with the same population loss. -/
def Flat (s : ℝ) (p : Weights) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ q ∈ U, q ≠ p ∧ loss s q = loss s p

omit hs hs' in
theorem flat_curve (f : ℝ → Weights) (hf : Continuous f) (hinj : Function.Injective f)
    (h : ∀ b ≤ 0, loss s (f b) = (1-s) / 3) : Flat s (f (-1)) := by
  intro U hU
  have hn : ∀ᶠ b in 𝓝[<] (-1 : ℝ), f b ∈ U :=
    (hf.continuousWithinAt (s := Iio (-1)) (x := -1)).eventually hU
  obtain ⟨b, hb, hlt⟩ := (hn.and self_mem_nhdsWithin).exists
  change b < -1 at hlt
  exact ⟨f b, hb, fun he => hlt.ne (hinj he), (h b (by linarith)).trans (h _ (by norm_num)).symm⟩

theorem flatA : Flat s (A (-1)) := by
  refine flat_curve A ?_ ?_ (fun _ hb => lossA hs hs' hb)
  · unfold A
    refine continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (continuous_pi fun i => ?_)))
    fin_cases i <;> simp <;> fun_prop
  · exact fun _ _ he => congrArg (fun p : Weights => p.2.2.2 2) he

theorem flatB : Flat s (B (-1)) := by
  refine flat_curve B ?_ ?_ (fun _ hb => lossB hs hs' hb)
  · unfold B
    refine continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (continuous_pi fun i => ?_)))
    fin_cases i <;> simp <;> fun_prop
  · exact fun _ _ he => congrArg (fun p : Weights => p.2.2.2 0) he

/-- Full statement of Proposition 4, including the population separation from its proof. -/
theorem proposition4 :
    ∃ p q : Weights, IsLocalMin (loss s) p ∧ IsLocalMin (loss s) q ∧
      Flat s p ∧ Flat s q ∧ full p ∧ full q ∧
      monosemanticity (params p) = 1 ∧ monosemanticity (params q) = 1/2 ∧
      loss s p = (1-s)/3 ∧ loss s q = (1-s)/3 ∧
      reconstruct (params p) ≠ reconstruct (params q) ∧
      separation s p q = 2*(1-s)/3 := by
  refine ⟨A (-1), B (-1), minA hs hs', minB hs hs', flatA hs hs', flatB hs hs',
    rankA _, rankB _, alignA _, alignB _, lossA hs hs' (by norm_num),
    lossB hs hs' (by norm_num), ?_, distance hs hs'⟩
  intro h
  have hm := distance hs hs'
  simp [separation, h] at hm
  linarith

#print axioms proposition4
end Law
end
end MAIS.AlignmentFrontier.FullRank
