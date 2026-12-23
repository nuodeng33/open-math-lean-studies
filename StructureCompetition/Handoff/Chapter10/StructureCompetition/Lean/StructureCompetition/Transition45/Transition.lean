module

public import StructureCompetition.Transition45.Assemble

/-! A simultaneous transition derived from the derivatives, guards, and a finite witness test after localizing. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

open Asymptotics Metric
variable {X Y M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {F : Source X → Y} {G : Set (Source X)} {D : Source X → ℝ}
    {p : Along} {x : Shape} {y : Site → X} {W S : Params → Shape}
    {b : Family X} {u : Site → Set X} {m : Source X → M} {k : Source X → ℝ} {r : ℝ}

variable [NormedSpace ℝ Y] [CompleteSpace Y]
    {α β : X →L[ℝ] ℝ} {N : Fin 4 → Params → ℝ}

def FullRank (N : Fin 4 → Params → ℝ) :=
  ∀ v : Shape, (∀ i, N i (0,v) = 0) → v = 0

def Still (N : Fin 4 → Params → ℝ) := ∀ i, N i ((1,0),0) = 0

theorem SevenTests.normal_charts (h : SevenTests F G α β ((0,p),x) y N)
    (rank : FullRank N) (st : Still N) :
    ∃ (W : Params → Shape) (b : Family X),
      SevenData F G (discMap α β) ((0,p),x) y W b ∧
      Regular W ((0,p),x) ∧ fderiv ℝ W ((0,p),x) ((1,0),0) = 0 := by
  obtain ⟨W,b,d,data,ne,eq⟩ := h.assemble
  refine ⟨W,b,data,?_,?_⟩
  · exact four_independent (fun i u => N i (0,u)) d ne rank (fun v => eq (0,v))
  funext i
  rw [eq,st i,mul_zero,Pi.zero_apply]

def LocalConclusion (U : Set X) (F : Source X → Y) (G : Set (Source X)) (m : Source X → M)
    (k : Source X → ℝ) (p : Along) (W S : Params → Shape) (b : Family X) (r : ℝ) :=
  ∀ᶠ τ in 𝓝 (0:ℝ), W (common S p τ) = 0 ∧
    (∀ i, b (ordinary i) () (common S p τ) ∈ validFiber U F G (common S p τ)) ∧
    distinguishes W S p r τ ∧ ∀ σ, allRegions U F G m k S p r τ σ

theorem SevenTests.transition (h : SevenTests F G α β ((0,p),x) y N)
    (rank : FullRank N) (st : Still N)
    (hm : ∀ z, AnalyticAt ℝ m z) (hk : ∀ z, AnalyticAt ℝ k z)
    {A : Site → Set X} (ha : ∀ i, A i ∈ 𝓝 (y i)) :
    ∃ (W : Params → Shape) (b : Family X) (u : Site → Set X) (S : Params → Shape) (r : ℝ),
      SevenData F G (discMap α β) ((0,p),x) y W b ∧
      (∀ i, IsOpen (u i) ∧ y i ∈ u i ∧ u i ⊆ A i) ∧
      (∀ i j, i ≠ j → Disjoint (u i) (u j)) ∧
      SignedNeighborhood W S (0,p) x r (Window (⋃ i, u i) F G m k W b) ∧
      AnalyticAt ℝ (path S p) 0 ∧
      ((fun τ => path S p τ-x) =O[𝓝 (0:ℝ)] (fun τ => τ^2)) ∧
      (Witnessed r S b m k (0,p) → LocalConclusion (⋃ i, u i) F G m k p W S b r) := by
  obtain ⟨W,b,data,reg,flat⟩ := h.normal_charts rank st
  obtain ⟨u,S,r,op,sep,ok⟩ := data.window reg hm hk ha
  exact ⟨W,b,u,S,r,data,op,sep,ok,ok.path_analytic,ok.displacement flat,ok.simultaneous⟩

end
end StructureCompetition.Transition45
