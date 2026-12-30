import LiftComponents

namespace SharedLift
open Metric StructureCompetition
open scoped RealInnerProductSpace
noncomputable section
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]

variable [FiniteDimensional ℝ E] [Nontrivial E]

def panel (f : P → E) (G : Finset (Occurrence f) → Prop)
    (A : Finset (Occurrence f)) (j k : ℕ) (δ r : ℝ) : Prop :=
  ∃ T : Finset (Part f), T.Nonempty ∧ T.card ≤ j ∧
    ∃ B, Extension (physical f G) A B T ∧ Robust (physical f G) A B k δ r

def threshold (f : P → E) (j : ℕ) : ℝ :=
  1 - (W_M f (sphere (0:E) 1) j)^2/2

variable {f : P → E} [Nonempty (ConnectedComponents (stableCore f))]

theorem intrinsicUpper (hf : ∀ p, f p ∈ sphere (0:E) 1) {j : ℕ} (hj : 1 ≤ j)
    {q : Q → P} (hq : Continuous q) (hs : Function.Surjective q)
    {G : Finset (Occurrence (f ∘ q)) → Prop} {A : Finset (Occurrence (f ∘ q))}
    {k : ℕ} {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hp : panel (f ∘ q) G A j k δ r) : r + δ ≤ threshold f j := by
  obtain ⟨T,ht,hc,B,hb,h⟩ := hp
  let : Nonempty (ConnectedComponents (robustLocus (f ∘ q))) := by
    obtain ⟨i,_⟩ := ht
    exact ⟨i⟩
  have h1 := obstructAll (physicalRound (f:=f ∘ q) (fun p => hf (q p)) G)
    hj ht hc hb h hr hδ
  obtain ⟨hm,hn⟩ := compactUnit (E:=E)
  have h2 := (theorem1_simultaneous_minimum f).1 Q q hq hs hm hn j hj
  have h3 : 0 ≤ W_M f (sphere (0:E) 1) j :=
    (W_inf_nonneg _ hm hn).trans (W_inf_le_W _ hm hn
      (fun c => (stableComponentSet_nonempty f c).image _) hj)
  change r+δ ≤ 1 - (W_R (f ∘ q) (sphere (0:E) 1) j)^2 / 2 at h1
  unfold threshold
  linarith [pow_le_pow_left₀ h3 h2 2]

theorem intrinsicLower (hf : ∀ p, f p ∈ sphere (0:E) 1) {j : ℕ} (hj : 1 ≤ j)
    {r δ : ℝ} (hl : r + δ < threshold f j)
    {G : Finset (Occurrence (f ∘ universalProj f)) → Prop}
    {A : Finset (Occurrence (f ∘ universalProj f))} {k : ℕ}
    (ha : Batch (physical (f ∘ universalProj f) G) A k) :
    panel (f ∘ universalProj f) G A j k δ r := by
  let : Nonempty (ConnectedComponents (robustLocus (f ∘ universalProj f))) :=
    nonempty_robust_universal_of_nonempty_stableCore f
  obtain ⟨hm,hn⟩ := compactUnit (E:=E)
  have he := ((theorem1_simultaneous_minimum f).2.2.2.2.2.2 hm hn).1 j hj
  unfold threshold at hl
  rw [← he] at hl
  obtain ⟨T,ht,hc,h⟩ := optimize
    (physicalRound (f:=f ∘ universalProj f) (fun p => hf _) G) hj hl
  exact ⟨T,ht,hc,h A k ha⟩

/-- Quantification is over all continuous surjections from the same universe. -/
def attainable (f : P → E) (j k : ℕ) (δ r : ℝ) : Prop :=
  ∃ (Q : Type u) (_ : TopologicalSpace Q) (q : Q → P),
    Continuous q ∧ Function.Surjective q ∧
      ∃ G A, panel (f ∘ q) G A j k δ r

theorem best (hf : ∀ p, f p ∈ sphere (0:E) 1)
    {j : ℕ} (hj : 1 ≤ j) (k : ℕ)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) :
    (∃ s : ℝ, r < s ∧ attainable f j k δ s) ↔ r + δ < threshold f j := by
  constructor
  · rintro ⟨s,h,Q',ts,q,hq,hs,G,A,hb⟩
    exact (add_lt_add_left h δ).trans_le
      (intrinsicUpper hf hj hq hs (hr.trans h.le) hδ hb)
  · intro ht
    obtain ⟨s,h₁,h₂⟩ := exists_between (show r < threshold f j - δ by linarith)
    refine ⟨s,h₁,universalSpace f,inferInstance,universalProj f,
       continuous_universalProj f,surjective_universalProj f,fun _ => True,∅,?_⟩
    exact intrinsicLower hf hj (by linarith) (batchOfFresh (freeCopies _) trivial _)

end
end SharedLift
