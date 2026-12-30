import GraftAll

namespace EdgeAssembly
open Metric StructureCompetition SharedLift Finset
open scoped RealInnerProductSpace
noncomputable section
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : Type*} [Fintype T]
variable {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
variable [FiniteDimensional ℝ E] [Nontrivial E]
variable {f : P → E} [Nonempty (ConnectedComponents (stableCore f))]

def strictPanel (f : P → E) (G : Finset (Occurrence f) → Prop)
    (A : Finset (Occurrence f)) (j k : ℕ) (δ r : ℝ) : Prop :=
  ∃ S : Finset (Part f), S.Nonempty ∧ S.card ≤ j ∧ ∃ B,
    Extension (physical f G) A B S ∧ allPositive (physical f G) A B k δ r

def feasible (f : P → E) (j k : ℕ) (δ r : ℝ) : Prop :=
  ∃ (Q : Type u) (_ : TopologicalSpace Q) (p : Q → P),
    Continuous p ∧ Function.Surjective p ∧
      ∃ G A, strictPanel (f ∘ p) G A j k δ r

theorem choosePanel (hf : ∀ p, f p ∈ sphere (0:E) 1) {j : ℕ} (hj : 1 ≤ j)
    {r δ : ℝ} (hl : r + δ < threshold f j)
    {G : Finset (Occurrence (f ∘ universalProj f)) → Prop}
    {A : Finset (Occurrence (f ∘ universalProj f))} {k : ℕ}
    (ha : Batch (physical (f ∘ universalProj f) G) A k) :
    strictPanel (f ∘ universalProj f) G A j k δ r := by
  obtain ⟨t,h₁,h₂⟩ := exists_between (show r < threshold f j - δ by linarith)
  obtain ⟨S,hs,hc,B,he,hb⟩ := intrinsicLower hf hj (show t+δ < threshold f j by linarith) ha
  exact ⟨S,hs,hc,B,he,stronger hb h₁⟩

theorem strictLimit (hf : ∀ p, f p ∈ sphere (0:E) 1) {j : ℕ} (hj : 1 ≤ j)
    {p : Q → P} (hq : Continuous p) (hs : Function.Surjective p)
    {G : Finset (Occurrence (f ∘ p)) → Prop} {A : Finset (Occurrence (f ∘ p))}
    {k : ℕ} {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hd : 0 < r+δ)
    (hp : strictPanel (f ∘ p) G A j k δ r) : r + δ < threshold f j := by
  obtain ⟨S,ht,hc,B,he,hb⟩ := hp
  obtain ⟨t,hl,hm⟩ := room hb hr hδ hd
  have hu : panel (f ∘ p) G A j 0 0 t := ⟨S,ht,hc,B,he,hm⟩
  have hx := intrinsicUpper hf hj hq hs (hd.trans hl).le le_rfl hu
  linarith

theorem exact (hf : ∀ p, f p ∈ sphere (0:E) 1) {j : ℕ} (hj : 1 ≤ j)
    (k : ℕ) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hd : 0 < r+δ) :
    feasible f j k δ r ↔ r+δ < threshold f j := by
  constructor
  · rintro ⟨Q,ts,p,hp,hq,G,A,h⟩
    exact strictLimit hf hj hp hq hr hδ hd h
  · intro h
    exact ⟨universalSpace f,inferInstance,universalProj f,
           continuous_universalProj f,surjective_universalProj f,fun _ => True,∅,
           choosePanel hf hj h (batchOfFresh (freeCopies _) trivial _)⟩

end
end EdgeAssembly
