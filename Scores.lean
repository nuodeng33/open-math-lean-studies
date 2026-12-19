module

public import Merge

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
open scoped Classical
section
variable {I X : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace X]

def least (f : I → X → ℝ) (x : X) := Finset.univ.inf' Finset.univ_nonempty fun i => f i x
def most (f : I → X → ℝ) (x : X) := Finset.univ.sup' Finset.univ_nonempty fun i => f i x

theorem least_le (f : I → X → ℝ) (x : X) (c : ℝ) :
    least f x ≤ c ↔ ∃ i, f i x ≤ c := by simp [least, Finset.inf'_le_iff]

theorem most_le (f : I → X → ℝ) (x : X) (c : ℝ) :
    most f x ≤ c ↔ ∀ i, f i x ≤ c := by simp [most, Finset.sup'_le_iff]

theorem least_lip {f : I → X → ℝ} (h : ∀ i, LipschitzWith 1 (f i)) : LipschitzWith 1 (least f) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  obtain ⟨i,hi⟩ := (least_le f y (least f y)).mp le_rfl
  have ht := (le_abs_self _).trans (show |f i x - f i y| ≤ _ from (h i).dist_le_mul x y)
  exact (least_le _ _ _).mpr ⟨i, by linarith⟩

theorem most_lip {f : I → X → ℝ} (h : ∀ i, LipschitzWith 1 (f i)) : LipschitzWith 1 (most f) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  apply (most_le _ _ _).mpr
  intro i
  have hi := (most_le f y (most f y)).mp le_rfl i
  have ht := (le_abs_self _).trans (show |f i x - f i y| ≤ _ from (h i).dist_le_mul x y)
  linarith
end

theorem projection_le (U W : Dict E m) (j : Fin m) (v : Dir E) :
    ⟪(U j : E),(v:E)⟫ - ⟪(W j : E),(v:E)⟫ ≤ dist U W := by
  rw [← inner_sub_left]
  refine (cs _ _).trans ?_
  rw [unit_norm,mul_one,← dist_eq_norm]
  exact dist_le_pi_dist U W j

/-- Minimum over permutations of the worst deficit, equivalently 1-ε minus
    the best possible worst alignment. -/
def recoverScore [NeZero m] (V : Dict E m) (ε : ℝ) : Dict E m → ℝ :=
  least fun τ : Equiv.Perm (Fin m) => most fun i U => 1 - ε - ⟪(U (τ i) : E),(V i : E)⟫

theorem recover_test [NeZero m] (V U : Dict E m) (ε : ℝ) :
    recoverScore V ε U ≤ 0 ↔ Recovers V U ε := by
  simp only [recoverScore,least_le,most_le,sub_nonpos,Recovers]

theorem recover_lip [NeZero m] (V : Dict E m) (ε : ℝ) :
    LipschitzWith 1 (recoverScore V ε) := by
  refine least_lip fun τ => most_lip fun i => LipschitzWith.of_le_add_mul _ fun U W => ?_
  simp only [NNReal.coe_one,one_mul]
  have h := projection_le W U (τ i) (V i)
  rw [dist_comm] at h
  linarith

theorem q_lip (u v : Dir E) (j : Fin m) (ε δ : ℝ) :
    LipschitzWith 1 (fun U : Dict E m => Q u v (U j) ε δ) := by
  have h (v : Dir E) :
      LipschitzWith 1 (fun U : Dict E m => ⟪(U j : E),(v:E)⟫ - 1 + δ) := by
    refine LipschitzWith.of_le_add_mul _ fun U W => ?_
    simp only [NNReal.coe_one, one_mul]
    linarith [projection_le U W j v]
  have h' : LipschitzWith 1 (fun U : Dict E m => Metric.infDist (U j:E) (wedge u v δ) - ε) := by
    apply LipschitzWith.mk_one
    intro U W
    rw [Real.dist_eq, sub_sub_sub_cancel_right, ← Real.dist_eq]
    refine ((Metric.lipschitz_infDist_pt _).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact dist_le_pi_dist U W j
  simpa only [max_self, Q] using h'.max ((h u).max (h v))

abbrev Triple (m : ℕ) := Fin m × {p : Fin m × Fin m // p.1 < p.2}

theorem triple_exists (hm : 2 ≤ m) : Nonempty (Triple m) :=
  ⟨⟨⟨0, Nat.zero_lt_of_lt (lt_of_lt_of_le Nat.one_lt_two hm)⟩,
    ⟨(⟨0, Nat.zero_lt_of_lt (lt_of_lt_of_le Nat.one_lt_two hm)⟩,
      ⟨1, lt_of_lt_of_le Nat.one_lt_two hm⟩), (show (0 : ℕ) < 1 from Nat.zero_lt_one)⟩⟩⟩

def mergeScore (V : Dict E m) (ε δ : ℝ) (hm : 2 ≤ m) : Dict E m → ℝ :=
  letI := triple_exists hm
  least fun t : Triple m => fun U => Q (V t.2.val.1) (V t.2.val.2) (U t.1) ε δ

theorem merge_lip (V : Dict E m) (ε δ : ℝ) (hm : 2 ≤ m) :
    LipschitzWith 1 (mergeScore V ε δ hm) := by
  letI := triple_exists hm
  exact least_lip fun _ => q_lip _ _ _ _ _

theorem nonradial_merge [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hl : 0 < lam) (hμ : Moment μ) (hn : ¬ FitsBudget lam μ m)
    (hu : Optimal lam μ U) (V : Dict E m) (ε δ : ℝ) (hm : 2 ≤ m) :
    mergeScore V ε δ hm U ≤ 0 ↔ LiveMerge lam μ V U ε δ := by
  letI := triple_exists hm
  have hr := (excess_activity hl hμ hn hu).2.2
  unfold mergeScore
  rw [least_le]
  constructor
  · rintro ⟨⟨j,⟨⟨i,k⟩,hik⟩⟩,hq⟩
    exact ⟨j,(hr j).live hl,i,k,hik,(q_test _ _ _ _ _).mp hq⟩
  rintro ⟨j,_,i,k,hik,h⟩
  exact ⟨⟨j,⟨(i,k),hik⟩⟩,(q_test _ _ _ _ _).mpr h⟩

#print axioms nonradial_merge
#print axioms recover_lip
#print axioms merge_lip
end Dictionary
