module

public import CostTransport.Main

@[expose] public section
namespace MultiplicationBudget.CostWindows
open ReverseBounds StableProfiles CostFlatness CostTransport Finset MeasureTheory Filter
noncomputable section

/-- Logarithmic support for a subfamily. Finiteness is in
Lebesgue measure, with no bound on the location or diameter. -/
structure Supports (P : Sample) (s : Finset ℕ) (A : Set ℝ) : Prop where
  measurable : MeasurableSet A
  finite : volume A ≠ ⊤
  contains : ∀ i ∈ s, ∀ t : ℝ, (P.g i).ρ t ≠ 0 → t ∈ A

def cover (P : Sample) (s : Finset ℕ) :=
  ⋃ i ∈ s, Set.Icc ((P.g i).y-2) (P.g i).y

def part (P : Sample) {s : Finset ℕ} (hs : s ⊆ P.s) : Sample where
  s := s
  g := P.g
  c := P.c
  old := P.old
  fresh := fun i hi => P.fresh i (hs hi)
  prior := fun i hi j hj => P.prior i (hs hi) j (hs hj)
  paid := fun i hi => P.paid i (hs hi)

def resize (P : Sample) (c : ℕ → ℝ) (hc : ∀ i ∈ P.s, P.c i ≤ c i) : Sample :=
  {P with c := c, paid := fun i hi => (P.paid i hi).trans (hc i hi)}

variable {P : Sample} {s : Finset ℕ} {A : Set ℝ}

lemma cover_support (P : Sample) (s : Finset ℕ) : Supports P s (cover P s) := by
  refine ⟨MeasurableSet.biUnion s.countable_toSet (fun _ _ => measurableSet_Icc),?_,?_⟩
  · exact (isCompact_biUnion s fun _ _ => isCompact_Icc).measure_lt_top.ne
  intro i hi t ne
  have inRow : t ∈ Set.Ioc ((P.g i).y-2) (P.g i).y :=
    by_contra fun bad => ne (LocalFlags.profile_window (P.g i).step bad)
  exact Set.mem_biUnion hi (Set.Ioc_subset_Icc_self inRow)

lemma Supports.part (h : Supports P s A) (hs : s ⊆ P.s) :
    Supports (part P hs) (part P hs).s A := ⟨h.measurable,h.finite,h.contains⟩

lemma Supports.resize (h : Supports P s A) {c : ℕ → ℝ} (hc : ∀ i ∈ P.s, P.c i ≤ c i) :
    Supports (resize P c hc) s A := ⟨h.measurable,h.finite,h.contains⟩

lemma Supports.off (h : Supports P P.s A) {t : ℝ} (no : t ∉ A) : P.field t = 0 :=
  sum_eq_zero fun i hi => by_contra fun ne => no (h.contains i hi t ne)

lemma Supports.variance (h : Supports P P.s A) (K : ℝ) :
    IntegrableOn (fun t => (P.field t-K)^2) A := by
  have ii : IntegrableOn (fun _ => K^2) A := integrableOn_const h.finite
  have eq (t : ℝ) : (P.field t-K)^2 = P.field t^2-2*K*P.field t+K^2 := by ring
  simp_rw [eq]
  exact (P.field_sq.integrableOn.sub ((P.total_integral.const_mul _).integrableOn)).add ii

end
end MultiplicationBudget.CostWindows
