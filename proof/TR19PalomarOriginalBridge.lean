module
public import TR19PalomarCore
public import TensorFrontiers.TR19.Answer
public import TensorFrontiers.TR19.Small.Periodic
public import TensorFrontiers.TR19.Xor.Table
@[expose] public section
set_option autoImplicit false
namespace Palomar.TR19.Bridge

theorem frobSq_eq : @Palomar.TR19.frobSq = @TensorFrontiers.TR19.frobSq := rfl
theorem unitInputs_eq : @Palomar.TR19.unitInputs = @TensorFrontiers.TR19.unitInputs := rfl
theorem contract_eq : @Palomar.TR19.contract = @TensorFrontiers.TR19.contract := rfl
theorem spectral_eq : @Palomar.TR19.spectral = @TensorFrontiers.TR19.spectral := rfl
theorem tau_eq : @Palomar.TR19.tau = @TensorFrontiers.TR19.tau := rfl
theorem hrDim_eq : @Palomar.TR19.hrDim = @TensorFrontiers.TR19.hrDim := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 8
    · interval_cases n <;> rfl
    · obtain ⟨k, hk⟩ : ∃ k, n = k + 8 := ⟨n-8, by omega⟩
      rw [hk, Palomar.TR19.hrDim, TensorFrontiers.TR19.hrDim, ih k (by omega)]
theorem Small_score_eq : @Palomar.TR19.Small.score = @TensorFrontiers.TR19.Small.score := rfl
theorem Small_count8_eq : @Palomar.TR19.Small.count8 = @TensorFrontiers.TR19.Small.count8 := rfl
theorem Small_applies_eq : @Palomar.TR19.Small.applies = @TensorFrontiers.TR19.Small.applies := rfl
theorem Small_regular_eq : @Palomar.TR19.Small.regular = @TensorFrontiers.TR19.Small.regular := rfl
theorem Xor_source_eq : @Palomar.TR19.Xor.source = @TensorFrontiers.TR19.Xor.source := rfl
theorem Xor_histogram_eq : @Palomar.TR19.Xor.histogram = @TensorFrontiers.TR19.Xor.histogram := by
  funext d n
  induction d with
  | zero => rfl
  | succ d ih => simp only [Palomar.TR19.Xor.histogram, TensorFrontiers.TR19.Xor.histogram,
      Xor_source_eq, ih]
theorem Xor_counts_eq : @Palomar.TR19.Xor.counts = @TensorFrontiers.TR19.Xor.counts := by
  funext d n j
  simp only [Palomar.TR19.Xor.counts, TensorFrontiers.TR19.Xor.counts, Xor_histogram_eq]
theorem Xor_omitted_eq : @Palomar.TR19.Xor.omitted = @TensorFrontiers.TR19.Xor.omitted := rfl
theorem Grid_tensors_eq : @Palomar.TR19.Grid.tensors = @TensorFrontiers.TR19.Grid.tensors := rfl
theorem Grid_inputs_eq : @Palomar.TR19.Grid.inputs = @TensorFrontiers.TR19.Grid.inputs := rfl
theorem Grid_score_eq : @Palomar.TR19.Grid.score = @TensorFrontiers.TR19.Grid.score := rfl
theorem Grid_inputMax_eq : @Palomar.TR19.Grid.inputMax = @TensorFrontiers.TR19.Grid.inputMax := rfl
theorem gK_eq : @Palomar.TR19.gK = @TensorFrontiers.TR19.gK := rfl
theorem gridConstant_eq : @Palomar.TR19.gridConstant = @TensorFrontiers.TR19.gridConstant := rfl
theorem Grid_resolution_eq : @Palomar.TR19.Grid.resolution = @TensorFrontiers.TR19.Grid.resolution := rfl
theorem Effective_productBound_eq : @Palomar.TR19.Effective.productBound = @TensorFrontiers.TR19.Effective.productBound := rfl
theorem Effective_splitBound_eq : @Palomar.TR19.Effective.splitBound = @TensorFrontiers.TR19.Effective.splitBound := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Palomar.TR19.Effective.splitBound,
      TensorFrontiers.TR19.Effective.splitBound, Effective_productBound_eq, ih]
theorem Effective_Projection_headsBound_eq : @Palomar.TR19.Effective.Projection.headsBound = @TensorFrontiers.TR19.Effective.Projection.headsBound := rfl
theorem Effective_Projection_padBound_eq : @Palomar.TR19.Effective.Projection.padBound = @TensorFrontiers.TR19.Effective.Projection.padBound := rfl
theorem Effective_Projection_reducedBound_eq : @Palomar.TR19.Effective.Projection.reducedBound = @TensorFrontiers.TR19.Effective.Projection.reducedBound := rfl
theorem Effective_Projection_nextBound_eq : @Palomar.TR19.Effective.Projection.nextBound = @TensorFrontiers.TR19.Effective.Projection.nextBound := rfl
theorem Effective_Projection_sweepBound_eq : @Palomar.TR19.Effective.Projection.sweepBound = @TensorFrontiers.TR19.Effective.Projection.sweepBound := by
  funext lower k b
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp only [Palomar.TR19.Effective.Projection.sweepBound,
      TensorFrontiers.TR19.Effective.Projection.sweepBound, Effective_Projection_headsBound_eq,
      Effective_Projection_nextBound_eq, ih]
theorem Effective_Projection_layersBound_eq : @Palomar.TR19.Effective.Projection.layersBound = @TensorFrontiers.TR19.Effective.Projection.layersBound := by
  funext d
  induction d with
  | zero => rfl
  | succ d ih => simp only [Palomar.TR19.Effective.Projection.layersBound,
      TensorFrontiers.TR19.Effective.Projection.layersBound, Effective_Projection_sweepBound_eq, ih]
theorem Effective_projectBound_eq : @Palomar.TR19.Effective.projectBound = @TensorFrontiers.TR19.Effective.projectBound := by
  funext b
  simp only [Palomar.TR19.Effective.projectBound, TensorFrontiers.TR19.Effective.projectBound,
    Effective_Projection_padBound_eq, Effective_Projection_layersBound_eq]
theorem Effective_startSize_eq : @Palomar.TR19.Effective.startSize = @TensorFrontiers.TR19.Effective.startSize := rfl
theorem Effective_after_eq : @Palomar.TR19.Effective.after = @TensorFrontiers.TR19.Effective.after := by
  funext f r b
  induction r generalizing b with
  | zero => rfl
  | succ r ih => simp only [Palomar.TR19.Effective.after, TensorFrontiers.TR19.Effective.after,
      Effective_splitBound_eq, ih]
theorem Effective_gapSize_eq : @Palomar.TR19.Effective.gapSize = @TensorFrontiers.TR19.Effective.gapSize := by
  funext f b
  simp only [Palomar.TR19.Effective.gapSize, TensorFrontiers.TR19.Effective.gapSize,
    Effective_splitBound_eq, Effective_after_eq]
theorem Effective_gapStep_eq : @Palomar.TR19.Effective.gapStep = @TensorFrontiers.TR19.Effective.gapStep := by
  funext f b
  simp only [Palomar.TR19.Effective.gapStep, TensorFrontiers.TR19.Effective.gapStep,
    Effective_gapSize_eq]
theorem Effective_rootSize_eq : @Palomar.TR19.Effective.rootSize = @TensorFrontiers.TR19.Effective.rootSize := by
  funext d f n
  simp only [Palomar.TR19.Effective.rootSize, TensorFrontiers.TR19.Effective.rootSize,
    Effective_splitBound_eq, Effective_after_eq, Effective_startSize_eq]
theorem Effective_decode_eq : @Palomar.TR19.Effective.decode = @TensorFrontiers.TR19.Effective.decode := by
  funext xs
  induction xs with
  | nil => rfl
  | cons z xs ih => simp only [Palomar.TR19.Effective.decode, TensorFrontiers.TR19.Effective.decode, ih]
theorem Effective_Codes_add_eq : @Palomar.TR19.Effective.Codes.add = @TensorFrontiers.TR19.Effective.Codes.add := rfl
theorem Effective_Codes_convolve_eq : @Palomar.TR19.Effective.Codes.convolve = @TensorFrontiers.TR19.Effective.Codes.convolve := by
  funext xs ys
  induction xs generalizing ys with
  | nil => rfl
  | cons z xs ih => simp only [Palomar.TR19.Effective.Codes.convolve,
      TensorFrontiers.TR19.Effective.Codes.convolve, Effective_Codes_add_eq, ih]
theorem Effective_Codes_digits_eq : @Palomar.TR19.Effective.Codes.digits = @TensorFrontiers.TR19.Effective.Codes.digits := rfl
theorem Effective_Codes_words_eq : @Palomar.TR19.Effective.Codes.words = @TensorFrontiers.TR19.Effective.Codes.words := by
  funext b n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Palomar.TR19.Effective.Codes.words,
      TensorFrontiers.TR19.Effective.Codes.words, Effective_Codes_digits_eq, ih]
theorem Effective_Codes_factors_eq : @Palomar.TR19.Effective.Codes.factors = @TensorFrontiers.TR19.Effective.Codes.factors := by
  funext b
  simp only [Palomar.TR19.Effective.Codes.factors, TensorFrontiers.TR19.Effective.Codes.factors,
    Effective_Codes_words_eq]
theorem Effective_universal_eq : @Palomar.TR19.Effective.universal = @TensorFrontiers.TR19.Effective.universal := by
  funext b
  simp only [Palomar.TR19.Effective.universal, TensorFrontiers.TR19.Effective.universal,
    Effective_Codes_factors_eq, Effective_Codes_convolve_eq]
theorem Effective_triple_eq : @Palomar.TR19.Effective.triple = @TensorFrontiers.TR19.Effective.triple := by
  funext a b c
  simp only [Palomar.TR19.Effective.triple, TensorFrontiers.TR19.Effective.triple,
    Small_applies_eq, Small_count8_eq, hrDim_eq]
theorem Effective_fourth_eq : @Palomar.TR19.Effective.fourth = @TensorFrontiers.TR19.Effective.fourth := by
  funext a k b c
  simp only [Palomar.TR19.Effective.fourth, TensorFrontiers.TR19.Effective.fourth, hrDim_eq]
theorem Effective_shortcut_eq : @Palomar.TR19.Effective.shortcut = @TensorFrontiers.TR19.Effective.shortcut := by
  funext d n
  simp only [Palomar.TR19.Effective.shortcut, TensorFrontiers.TR19.Effective.shortcut,
    Effective_triple_eq, Effective_fourth_eq]
theorem Effective_quick_eq : @Palomar.TR19.Effective.quick = @TensorFrontiers.TR19.Effective.quick := by
  funext d n
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [Palomar.TR19.Effective.quick, TensorFrontiers.TR19.Effective.quick,
      Effective_shortcut_eq, hrDim_eq, ih]
    by_cases h : (∏ i : Fin d, n i.castSucc) ≤ n (Fin.last d)
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
      cases TensorFrontiers.TR19.Effective.shortcut n <;> rfl

theorem Effective_oddPrefix_eq : @Palomar.TR19.Effective.oddPrefix = @TensorFrontiers.TR19.Effective.oddPrefix := by
  funext d n
  rcases d with _|_|_|d
  · rfl
  · rfl
  · rfl
  · simp only [Palomar.TR19.Effective.oddPrefix, TensorFrontiers.TR19.Effective.oddPrefix,
      hrDim_eq, Effective_quick_eq]
theorem Effective_fourSpecial_eq : @Palomar.TR19.Effective.fourSpecial = @TensorFrontiers.TR19.Effective.fourSpecial := rfl
theorem Effective_extra_eq : @Palomar.TR19.Effective.extra = @TensorFrontiers.TR19.Effective.extra := rfl
theorem Effective_dispatch_eq : @Palomar.TR19.Effective.dispatch = @TensorFrontiers.TR19.Effective.dispatch := by
  funext d n
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [Palomar.TR19.Effective.dispatch, TensorFrontiers.TR19.Effective.dispatch,
      Effective_quick_eq, Effective_oddPrefix_eq, Effective_extra_eq, ih, hrDim_eq, Xor_counts_eq]
    cases TensorFrontiers.TR19.Effective.quick (d+1) n with
    | some k => rfl
    | none =>
      cases TensorFrontiers.TR19.Effective.oddPrefix n with
      | some k => rfl
      | none =>
        cases TensorFrontiers.TR19.Effective.extra n with
        | some k => rfl
        | none => cases TensorFrontiers.TR19.Effective.dispatch d (fun i => n i.succ) <;> rfl


def toOriginal (o : Palomar.TR19.Effective.Output) : TensorFrontiers.TR19.Effective.Output :=
  ⟨o.coefficients, o.lower, o.upper⟩

theorem contains_eq (o : Palomar.TR19.Effective.Output) (x : ℝ) :
    o.Contains x ↔ (toOriginal o).Contains x := by
  simp only [Palomar.TR19.Effective.Output.Contains, TensorFrontiers.TR19.Effective.Output.Contains,
    toOriginal, Effective_decode_eq]

theorem identifies_eq (o : Palomar.TR19.Effective.Output) (x : ℝ) :
    o.Identifies x ↔ (toOriginal o).Identifies x := by
  simp only [Palomar.TR19.Effective.Output.Identifies, TensorFrontiers.TR19.Effective.Output.Identifies,
    toOriginal, Effective_decode_eq]
  simp only [Palomar.TR19.Effective.Output.Contains, TensorFrontiers.TR19.Effective.Output.Contains,
    Effective_decode_eq]

theorem enumerate_eq {d : ℕ} (f : ℕ → ℕ) (n : Fin d → ℕ) :
    toOriginal (Palomar.TR19.Effective.enumerate f n) = TensorFrontiers.TR19.Effective.enumerate f n := by
  simp only [Palomar.TR19.Effective.enumerate, TensorFrontiers.TR19.Effective.enumerate,
    toOriginal, Effective_rootSize_eq, Effective_gapStep_eq, Effective_universal_eq, gK_eq, Grid_resolution_eq]

theorem arithmetic_eq {d : ℕ} (n : Fin d → ℕ) :
    toOriginal (Palomar.TR19.Effective.arithmetic n) = TensorFrontiers.TR19.Effective.arithmetic n := by
  simp only [Palomar.TR19.Effective.arithmetic, TensorFrontiers.TR19.Effective.arithmetic,
    Effective_projectBound_eq, enumerate_eq]

theorem linear_eq (m : ℕ) :
    toOriginal (Palomar.TR19.Effective.linear m) = TensorFrontiers.TR19.Effective.linear m := rfl

theorem solve_eq {d : ℕ} (n : Fin d → ℕ) :
    toOriginal (Palomar.TR19.solve n) = TensorFrontiers.TR19.solve n := by
  unfold Palomar.TR19.solve TensorFrontiers.TR19.solve
  rw [Effective_dispatch_eq]
  cases TensorFrontiers.TR19.Effective.dispatch d n with
  | none => exact arithmetic_eq n
  | some m => exact linear_eq m

theorem solve_coeffs {d : ℕ} (n : Fin d → ℕ) :
    (Palomar.TR19.solve n).coefficients = (TensorFrontiers.TR19.solve n).coefficients :=
  congrArg TensorFrontiers.TR19.Effective.Output.coefficients (solve_eq n)

theorem solve_lower {d : ℕ} (n : Fin d → ℕ) :
    (Palomar.TR19.solve n).lower = (TensorFrontiers.TR19.solve n).lower :=
  congrArg TensorFrontiers.TR19.Effective.Output.lower (solve_eq n)

theorem solve_upper {d : ℕ} (n : Fin d → ℕ) :
    (Palomar.TR19.solve n).upper = (TensorFrontiers.TR19.solve n).upper :=
  congrArg TensorFrontiers.TR19.Effective.Output.upper (solve_eq n)

#print axioms solve_eq
#print axioms identifies_eq
#print axioms contains_eq
end Palomar.TR19.Bridge
