import PairsWidths

noncomputable section
namespace RootBudget

open Topology Filter StructureCompetition SupportChoice Finset
variable {ι B : Type} [Fintype ι] [DecidableEq ι]
variable {S : B → Word ι → Prop} {r j : ℕ}

variable [TopologicalSpace B]

def activeSpace (w : Finset (Word ι)) : Submodule ℂ (Vec (Word ι)) where
  carrier := face w
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    change x i + y i = 0
    rw [hx i hi,hy i hi,zero_add]
  smul_mem' := by
    intro c x hx i hi
    change c • x i = (0 : ℂ)
    rw [hx i hi,smul_zero]

def space (S : B → Word ι → Prop) (b : B) := activeSpace (accepted S b)

omit [TopologicalSpace B] in
theorem finiteChoices (S : B → Word ι → Prop) : (Set.range (space S)).Finite := by
  classical
  exact (Set.finite_range (activeSpace (ι := ι))).subset fun _ ⟨b,e⟩ => ⟨accepted S b,e⟩

theorem upperClosed (h : ∀ i, IsClosed {b | S b i}) : Upper (space S) := by
  intro b
  have hh : ∀ᶠ c in 𝓝 b, ∀ i, S c i → S b i := by
    apply eventually_all.mpr
    intro i
    by_cases he : S b i
    · exact Eventually.of_forall (fun _ _ => he)
    · have ha : {x | S x i}ᶜ ∈ 𝓝 b := (h i).isOpen_compl.mem_nhds he
      exact Eventually.mono ha (fun _ hx hs => (hx hs).elim)
  filter_upwards [hh] with c hc
  intro v hv
  change ∀ i, i ∉ accepted S b → v i = 0
  intro i hi
  exact hv i (fun he => hi ((membership b i).mpr (hc i ((membership c i).mp he))))

variable [Nonempty B]

def Preserved (S : B → Word ι → Prop) (r : ℕ) (z : ℝ) : Prop :=
  W_R (out (space S)) (test (Word ι)) r = z ∧
  W_M (out (space S)) (test (Word ι)) r = z ∧
  ∀ (D : Type) [TopologicalSpace D] (q : D → Pts (space S)),
    Continuous q → Function.Surjective q →
    (Nonempty (ConnectedComponents (robustLocus (out (space S) ∘ q))) →
      z ≤ W_R (out (space S) ∘ q) (test (Word ι)) r) ∧
    (Nonempty (ConnectedComponents (stableCore (out (space S) ∘ q))) →
      z ≤ W_M (out (space S) ∘ q) (test (Word ι)) r)

theorem bridge (h : ∀ i, IsClosed {b | S b i}) (hr : 1 ≤ r) :
    Preserved S r (faceScore (accepted S) r) :=
  SupportChoice.minimum _ (upperClosed h) (finiteChoices _) test_compact test_nonempty hr


end RootBudget
