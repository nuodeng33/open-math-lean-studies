module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory OriginalOuter OriginalIndex WeightedSinc DiscreteFourier
noncomputable section

/-- The original uniform positive-pivot source, on the exact finite
source set (without altering its support or values). -/
def sourceLaw (P : Finset ℕ) (hP : 0 < P.card) : Law where
  A := P
  inst := inferInstance
  w := prefixWeight
  x := fun i => (i.val:ℤ)
  nonneg := prefix_nonneg
  total := prefix_total (by simpa using hP)

lemma source_phi (P : Finset ℕ) (hP : 0 < P.card) (t : ℝ) :
    (sourceLaw P hP).phi t = OriginalOuter.mu P t := by
  unfold Law.phi sourceLaw WeightedSinc.fourier OriginalOuter.mu
    OriginalOuter.muWeight prefixWeight WideWeightedActivation.phi tone
  simp only [Fintype.card_coe,Int.cast_natCast]
  exact sum_coe_sort P (fun x => (↑(1 / (P.card : ℝ)) : ℂ) * FrequencyPacking.phase (t * ↑x))

/-- Actual equal mixture on disjoint labels, including the case where
the first source is mixed with itself, as in preparation one. -/
def mixtureLaw (p q : Law) : Law where
  A := p.A ⊕ q.A
  inst := inferInstance
  w := Sum.elim (fun i => p.w i/2) (fun i => q.w i/2)
  x := Sum.elim p.x q.x
  nonneg := fun i => by cases i <;> exact div_nonneg (by first | exact p.nonneg _ | exact q.nonneg _) (by norm_num)
  total := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,← sum_div,p.total,q.total]
    norm_num

lemma mixture_phi (p q : Law) (t : ℝ) :
    (mixtureLaw p q).phi t = FourierSharing.mixed (p.phi t) (q.phi t) := by
  unfold Law.phi mixtureLaw FourierSharing.mixed WeightedSinc.fourier
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Complex.ofReal_div,Complex.ofReal_ofNat]
  simp_rw [div_mul_eq_mul_div,← sum_div]
  ring

/-- This is the actual starting characteristic function of preparation i,
not merely an assumed law with the desired Fourier behavior. -/
theorem original_starting_mixture (P Q : Finset ℕ) (hP : 0 < P.card) (hQ : 0 < Q.card) (t : ℝ) :
    (mixtureLaw (sourceLaw P hP) (sourceLaw Q hQ)).phi t =
      FourierSharing.mixed (OriginalOuter.mu P t) (OriginalOuter.mu Q t) := by
  rw [mixture_phi,source_phi,source_phi]

/-- Outside the actual preparation indices, use the dummy unit law.
This avoids adding an unsupported nonempty hypothesis on unused source
indices in the original one-based weighted inequality. -/
def sourceLawOrOne (P : Finset ℕ) : Law :=
  if hP : 0 < P.card then sourceLaw P hP else Law.one

lemma sourceLawOrOne_phi (P : Finset ℕ) (hP : 0 < P.card) (t : ℝ) :
    (sourceLawOrOne P).phi t = OriginalOuter.mu P t := by
  unfold sourceLawOrOne
  rw [dite_eq_left hP]
  exact source_phi P hP t

/-- The entire family of original source exponents is precisely the
shared product in WEIGHTED-FOURIER (1), with natural exponents supplied
by the actual repeated sum depths. -/
theorem source_product_identity (g : ℕ) (G : ℕ → Finset ℕ) (h : ℕ → ℕ)
    (hg : 0 < g) (hG : ∀ i ∈ indices g, 0 < (G i).card) (t : ℝ) :
    (∏ i ∈ indices g, ‖(mixtureLaw (sourceLawOrOne (G i))
      (sourceLawOrOne (G 1))).phi t‖^(h i)) =
        sharedProductOne g G (fun i => h i) t := by
  unfold sharedProductOne
  apply prod_congr rfl
  intro i hi
  rw [mixture_phi,sourceLawOrOne_phi _ (hG _ hi),sourceLawOrOne_phi _ (hG 1 (by
    unfold indices
    exact mem_Icc.2 ⟨le_rfl,hg⟩)),Real.rpow_natCast]

end
end MultiplicationBudget.RollingFourier
