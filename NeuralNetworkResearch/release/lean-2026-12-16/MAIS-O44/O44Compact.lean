import O44Delete
import O44Envelope

/-! # O44: discharge the common-domain hypothesis in the original tied network -/
open IntegralAscent.MAIS.O47 Matrix MeasureTheory Set

namespace O44

noncomputable section
variable {k m n : ℕ} {S : ℝ}

abbrev diagAt (p : Params n m) (i : Fin m) := (p.1ᵀ * p.1) i i

theorem shorten_all (h0 : 0 ≤ S) (h1 : S < 1) (p : Params n (k+1)) (A : Finset (Fin (k+1))) :
    ∃ q : Params n (k+1), taskLoss S q ≤ taskLoss S p ∧ interference q.1 ≤ interference p.1 ∧
      (∀ j, diagAt q j ≤ diagAt p j) ∧ ∀ j ∈ A, diagAt q j ≤ bound S := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨p, le_rfl, le_rfl, fun _ => le_rfl, by simp⟩
  | @insert i A _ ih =>
    obtain ⟨q,hL,hR,hD,hA⟩ := ih
    by_cases h : diagAt q i ≤ bound S
    · exact ⟨q, hL, hR, hD, fun j hj => by
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact h
        · exact hA j hj⟩
    obtain ⟨t, hL', hR'⟩ := delete_long h0 h1 q i (not_le.mp h).le
    have hD' (j) : diagAt (eraseCol S q i t) j ≤ diagAt q j := by
      unfold diagAt
      rw [gram_erase]
      split
      · rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun r _ => mul_self_nonneg _
      · exact le_rfl
    refine ⟨_, hL'.trans hL, hR'.trans hR, fun j => (hD' j).trans (hD j), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simpa only [diagAt, gram_erase, true_or, if_true] using (bound_pos h1).le
    · exact (hD' j).trans (hA j hj)

private theorem gram_le {p : Params n m} (hb : ∀ i, diagAt p i ≤ bound S) (i j : Fin m) :
    |(p.1ᵀ * p.1) i j| ≤ bound S := by
  have h (r : Fin n) : |p.1 r i * p.1 r j| ≤
      (p.1 r i * p.1 r i + p.1 r j * p.1 r j) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (p.1 r i - p.1 r j), sq_nonneg (p.1 r i + p.1 r j)]
  simp only [diagAt, Matrix.mul_apply, Matrix.transpose_apply] at hb ⊢
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun r _ => h r)).trans ?_)
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith [hb i, hb j]

private theorem signal_le {p : Params n m} (hb : ∀ i, diagAt p i ≤ bound S)
    {x : Fin m → ℝ} (hx : ∀ j, x j ∈ Icc (0:ℝ) 1) (i : Fin m) :
    |((p.1ᵀ * p.1) *ᵥ x) i| ≤ m * bound S := by
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin m, bound S := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (hx j).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hx j).2).trans (gram_le hb i j)
    _ = _ := by simp

def trim (S : ℝ) (p : Params n m) : Params n m :=
  (p.1, fun i => max (-(m * bound S)) (min (1+m * bound S) (p.2 i)))

private theorem trim_cost {a b x B : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (ha : |a| ≤ B) :
    (x - max (a + max (-B) (min (1+B) b)) 0)^2 ≤ (x - max (a + b) 0)^2 := by
  have h := abs_le.mp ha
  rcases le_total b (-B) with hb | hb
  · rw [min_eq_right (by linarith : b ≤ 1+B), max_eq_left hb,
      max_eq_right (by linarith : a + -B ≤ 0), max_eq_right (by linarith : a+b ≤ 0)]
  rcases le_total b (1+B) with hb'|hb'
  · rw [min_eq_right hb', max_eq_right hb]
  · rw [min_eq_left hb', max_eq_right (by linarith : -B ≤ 1+B),
      max_eq_left (by linarith : 0 ≤ a + (1+B)), max_eq_left (by linarith : 0 ≤ a+b)]
    nlinarith [mul_nonneg (show 0 ≤ b-(1+B) by linarith)
      (show 0 ≤ 2*a+b+(1+B)-2*x by linarith [hx.2])]

theorem trim_loss (h0 : 0 ≤ S) (h1 : S < 1) (p : Params n m) (hb : ∀ i, diagAt p i ≤ bound S) :
    taskLoss S (trim S p) ≤ taskLoss S p := by
  unfold taskLoss
  apply integral_mono_ae
  · apply integrable_dataLaw h0 h1.le; unfold network; fun_prop
  · apply integrable_dataLaw h0 h1.le; unfold network; fun_prop
  filter_upwards [dataLaw_ae_cube m S] with x hx
  exact Finset.sum_le_sum fun i _ => trim_cost (mem_univ_pi.mp hx i) (signal_le hb (mem_univ_pi.mp hx) i)

def box (n m : ℕ) (S : ℝ) : Set (Params n m) :=
  (Icc (-(bound S + 1)) (bound S + 1)).matrix ×ˢ
    univ.pi (fun _ => Icc (-(m * bound S)) (1+m * bound S))

theorem trim_mem (h1 : S < 1) (p : Params n m) (hb : ∀ i, diagAt p i ≤ bound S) :
    trim S p ∈ box n m S := by
  have hpos := bound_pos h1
  constructor
  · rw [Set.mem_matrix]
    intro r i
    have h : p.1 r i * p.1 r i ≤ bound S := by
      have hu := hb i
      simp only [diagAt, Matrix.mul_apply, Matrix.transpose_apply] at hu
      exact (Finset.single_le_sum (f := fun j => p.1 j i * p.1 j i)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ r)).trans hu
    change p.1 r i ∈ Icc _ _
    constructor <;> nlinarith [sq_nonneg (p.1 r i - 1/2), sq_nonneg (p.1 r i + 1/2)]
  · intro i _
    have hm : 0 ≤ m * bound S := by positivity
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem loss_continuous (h0 : 0 ≤ S) (h1 : S < 1) :
    Continuous (taskLoss (n:=n) (m:=m) S) := by
  letI : Fact (0 ≤ S) := ⟨h0⟩
  letI : Fact (S ≤ 1) := ⟨h1.le⟩
  letI : IsProbabilityMeasure (dataLaw m S) := by unfold dataLaw; infer_instance
  letI : FirstCountableTopology (Matrix (Fin n) (Fin m) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin m → ℝ))
  letI : LocallyCompactSpace (Matrix (Fin n) (Fin m) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin m → ℝ))
  let f (p : Params n m) (x : Fin m → ℝ) := ∑ i, (x i - network p x i)^2
  have hf : Continuous f.uncurry := by
    simp only [f, network]
    fun_prop
  have h := continuous_parametric_integral_of_continuous (μ := dataLaw m S) hf
    (isCompact_univ_pi fun _ : Fin m => (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)))
  unfold taskLoss
  simpa only [Measure.restrict_eq_self_of_ae_mem (dataLaw_ae_cube m S), f] using h

theorem penalty_continuous :
    Continuous (fun p : Params n m => interference p.1) := by
  simp only [interference_eq_gram]
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  split_ifs <;> fun_prop

theorem physical_reduction (h0 : 0 ≤ S) (h1 : S < 1) :
    Reduction (taskLoss S) (fun p => interference p.1) (box n (k+1) S) := by
  have hd (p : Params n (k+1)) : ∃ q ∈ box n (k+1) S,
      taskLoss S q ≤ taskLoss S p ∧ interference q.1 ≤ interference p.1 := by
    obtain ⟨q,hL,hR,_,hb⟩ := shorten_all h0 h1 p Finset.univ
    have hB := fun j => hb j (Finset.mem_univ j)
    exact ⟨trim S q, trim_mem h1 q hB, (trim_loss h0 h1 q hB).trans hL, hR⟩
  refine ⟨isCompact_Icc.matrix.prod (isCompact_univ_pi fun _ => isCompact_Icc), ?_,
    loss_continuous h0 h1, penalty_continuous, ?_, hd⟩
  · obtain ⟨q,hq,_⟩ := hd (0,0)
    exact ⟨q,hq⟩
  · intro p _
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Original #64 endpoint on the full parameter space, with the winning
unregularized optimizer and its least *ordered* interference as outputs. -/
theorem physical_endpoint (hsize : n < m) (h0 : 0 < S) (h1 : S < 1) :
    (∀ t : ℝ, 0 ≤ t → (argminSet (n:=n) (m:=m) S t).Nonempty) ∧
    ∃ u ∈ argminSet (n:=n) (m:=m) S 0,
      (∀ p ∈ argminSet (n:=n) (m:=m) S 0, interference u.1 ≤ interference p.1) ∧
      HasDerivWithinAt (value (taskLoss (n:=n) (m:=m) S) (fun p => interference p.1))
        (interference u.1) (Ici 0) 0 := by
  cases m with
  | zero => omega
  | succ k =>
    have H := physical_reduction (n:=n) (k:=k) h0.le h1
    constructor
    · intro t ht
      obtain ⟨x,_,_,hx⟩ := H.attained ht
      exact ⟨x,hx⟩
    · obtain ⟨u,_,hu,hsec,hd⟩ := H.right_derivative
      refine ⟨u, ?_, ?_, hd⟩
      · intro x
        simpa only [objective, zero_mul, add_zero] using hu x
      · intro p hp
        have he := hp u
        simp only [objective, zero_mul, add_zero] at he
        exact hsec p (le_antisymm he (hu p))

end
end O44

#print axioms O44.physical_reduction
#print axioms O44.physical_endpoint
