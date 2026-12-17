module

public import MAISRightLimit

@[expose] public section

/-! Clipped projections, Theorem 5. Actual infimum over arbitrary tied weights with at
most one nonzero entry per column; stacked witnesses use a linear bottleneck (no hidden ReLU). -/
open MeasureTheory Set
open scoped BigOperators
namespace MAIS.AlignmentFrontier.Tied
noncomputable section
variable {m n t : ℕ}

abbrev Mat (m n : ℕ) := Fin n → Fin m → ℝ

def Sparse (W : Mat m n) : Prop :=
  ∀ i j k, W j i ≠ 0 → W k i ≠ 0 → j = k

def mid (W : Mat m n) (x : Fin m → ℝ) (j : Fin n) : ℝ :=
  ∑ i, W j i * x i

def output (W : Mat m n) (b x : Fin m → ℝ) (i : Fin m) : ℝ :=
  relu ((∑ j, W j i * mid W x j) + b i)

def err (W : Mat m n) (b x : Fin m → ℝ) (i : Fin m) : ℝ :=
  (x i - output W b x i)^2

def loss (s : ℝ) (W : Mat m n) (b : Fin m → ℝ) : ℝ :=
  ∫ x, ∑ i, err W b x i ∂inputLaw m s

def Q (m n : ℕ) (s : ℝ) : ℝ :=
  sInf {a | ∃ (W : Mat m n) (b : Fin m → ℝ), Sparse W ∧ loss s W b = a}

theorem lower (s : ℝ) (W : Mat m n) (b : Fin m → ℝ) : 0 ≤ loss s W b :=
  integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem Q_le {W : Mat m n} (hW : Sparse W) (b : Fin m → ℝ) (s : ℝ) :
    Q m n s ≤ loss s W b := by
  unfold Q
  refine csInf_le ?_ ⟨W,b,hW,rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨w,d,_,rfl⟩
  exact lower s w d

def risk (s : ℝ) (W : Mat m n) (b : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∫ x, err W b x i ∂inputLaw m s

theorem err_cont (W : Mat m n) (b : Fin m → ℝ) (i : Fin m) :
    Continuous (fun x => err W b x i) := by
  unfold err output mid relu
  fun_prop

theorem loss_eq_sum {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (W : Mat m n) (b : Fin m → ℝ) :
    loss s W b = ∑ i, risk s W b i :=
  integral_finsetSum _ (fun i _ => input_integrable hs hs' (err_cont W b i))

abbrev Slot (n t : ℕ) := Fin n ⊕ Fin n ⊕ Fin t
def entry (w : ℝ) (j : Fin n) : Slot n t → ℝ
  | .inl i => if j = i then w else 0
  | .inr (.inl i) => if j = i then -w else 0
  | .inr (.inr _) => 0

def bias (s d : ℝ) : Slot n t → ℝ
  | .inl _ | .inr (.inl _) => d
  | .inr (.inr _) => (1-s)/2

variable (c : Slot n t ≃ Fin m)
def stack (w : ℝ) : Mat m n := fun j i => entry w j (c.symm i)
def offsets (s d : ℝ) : Fin m → ℝ := fun i => bias s d (c.symm i)

theorem stack_sparse (w : ℝ) : Sparse (stack c w) := by
  intro i j k
  obtain ⟨l,rfl⟩ := c.surjective i
  rcases l with l | (l | l)
  · simp [stack, entry]
    exact fun h _ h' _ => h.trans h'.symm
  · simp [stack, entry]
    exact fun h _ h' _ => h.trans h'.symm
  · simp [stack, entry]

theorem mid_stack (w : ℝ) (x : Fin m → ℝ) (i : Fin n) :
    mid (stack c w) x i = w * x (c (.inl i)) + -w * x (c (.inr (.inl i))) := by
  rw [mid, ← c.sum_comp (fun a => stack c w i a * x a)]
  simp [Fintype.sum_sum_type, stack, entry, ite_mul]

theorem err_stack (s w d : ℝ) (x : Fin m → ℝ) (i : Fin n) :
    err (stack c w) (offsets c s d) x (c (.inl i)) +
    err (stack c w) (offsets c s d) x (c (.inr (.inl i))) =
      tiedLoss w (-w) d d (x (c (.inl i))) (x (c (.inr (.inl i)))) := by
  simp only [err, output, mid_stack]
  simp [stack, offsets, entry, bias, ite_mul, tiedLoss]

theorem pair_risk {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (w d : ℝ) (i : Fin n) :
    risk s (stack c w) (offsets c s d) (c (.inl i)) +
    risk s (stack c w) (offsets c s d) (c (.inr (.inl i))) =
      pairExpectation s (tiedLoss w (-w) d d) := by
  have hc : Continuous (Function.uncurry (tiedLoss w (-w) d d)) := by
    unfold Function.uncurry tiedLoss relu
    fun_prop
  cases m with
  | zero => exact Fin.elim0 (c (.inl i))
  | succ l =>
    unfold risk
    rw [← integral_add (input_integrable hs hs' (err_cont _ _ _))
      (input_integrable hs hs' (err_cont _ _ _)),
      ← integral_pair_mixture hs hs' hc, ← integral_pair_eval hs hs'
        (c (.inl i)) (c (.inr (.inl i))) (by simp) hc]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => err_stack c s w d x i)

theorem rest_risk {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (w d : ℝ) (i : Fin t) :
    risk s (stack c w) (offsets c s d) (c (.inr (.inr i))) = variance s := by
  have hm : 0 ≤ (1-s)/2 := by linarith
  simp [risk, err, output, stack, offsets, entry, bias, relu, max_eq_right hm]
  rw [marginal_integral hs hs' (c (.inr (.inr i))) (f := fun x => (x-(1-s)/2)^2)
    (by fun_prop), integral_constant_prediction hs hs']
  ring

theorem stack_loss {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (w d : ℝ) :
    loss s (stack c w) (offsets c s d) =
      (t:ℝ) * variance s + (n:ℝ) * pairExpectation s (tiedLoss w (-w) d d) := by
  rw [loss_eq_sum hs hs', ← c.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← add_assoc, ← Finset.sum_add_distrib, add_comm]
  simp [pair_risk c hs hs', rest_risk c hs hs']

theorem opposite (u b : ℝ) (hu : 0 ≤ u) :
    tiedLoss (Real.sqrt u) (-Real.sqrt u) b b =
      fun x y => (x - relu (u*(x-y)+b))^2 + (y - relu (u*(y-x)+b))^2 := by
  funext x y
  have hw := Real.sq_sqrt hu
  have h1 : Real.sqrt u * (Real.sqrt u * x + -Real.sqrt u * y) = u*(x-y) := by
    linear_combination (x-y) * hw
  have h2 : -Real.sqrt u * (Real.sqrt u * x + -Real.sqrt u * y) = u*(y-x) := by
    linear_combination (y-x) * hw
  simp only [tiedLoss, h1, h2]

theorem choose_pair {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ w d : ℝ, pairExpectation s (tiedLoss w (-w) d d) ≤ min
      (variance s - (1-s)*s^4/6) ((1-s)^2/3 - (1-s)^3/(24*(1+3*s))) := by
  rw [min_def]
  split
  · refine ⟨Real.sqrt (1/2), (1-s)/2, ?_⟩
    rw [opposite _ _ (by norm_num)]
    convert clipped_pair_bound s hs.le hs'.le using 2
    funext x y
    unfold clippedLoss
    ring_nf
  · have hq := sub_pos.mpr hs'
    have hu : 0 ≤ optimalScale s := by unfold optimalScale; positivity
    refine ⟨Real.sqrt (optimalScale s), 0, ?_⟩
    rw [opposite _ _ hu, ← scaled_pair_optimal_value s hs hs']
    simp only [add_zero]
    exact le_rfl

/-- Theorem 5: global tied-network upper bound and both strict calibration gaps. -/
theorem theorem5 {s : ℝ} (hn : 1 ≤ n) (hm : 2*n ≤ m) (hs : 0 < s) (hs' : s < 1) :
    let bound := ((m-2*n : ℕ):ℝ) * variance s + (n:ℝ) * min
      (variance s - (1-s)*s^4/6) ((1-s)^2/3 - (1-s)^3/(24*(1+3*s)))
    Q m n s ≤ bound ∧ bound <
      min (((m-n : ℕ):ℝ) * variance s)
        ((n:ℝ)*(1-s)^2/3 + ((m-2*n : ℕ):ℝ)*variance s) := by
  have hcard : Fintype.card (Slot n (m-2*n)) = Fintype.card (Fin m) := by
    simp [Slot, Fintype.card_sum]
    omega
  obtain ⟨col⟩ := Fintype.card_eq.mp hcard
  obtain ⟨w,d,hwd⟩ := choose_pair hs hs'
  have hq := sub_pos.mpr hs'
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  dsimp only
  constructor
  · apply (Q_le (stack_sparse col w) (offsets col s d) s).trans
    rw [stack_loss col hs.le hs'.le]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hwd hpos.le) _
  · apply lt_min
    · have hv := (min_le_left (variance s - (1-s)*s^4/6)
        ((1-s)^2/3 - (1-s)^3/(24*(1+3*s)))).trans_lt (sub_lt_self _ (by positivity))
      rw [show m-n=m-2*n+n by omega, Nat.cast_add]
      linarith [mul_lt_mul_of_pos_left hv hpos]
    · have ha := (min_le_right (variance s - (1-s)*s^4/6)
        ((1-s)^2/3 - (1-s)^3/(24*(1+3*s)))).trans_lt (sub_lt_self _ (by positivity))
      linarith [mul_lt_mul_of_pos_left ha hpos]

#print axioms theorem5

end
end MAIS.AlignmentFrontier.Tied
