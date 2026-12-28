import SupportSix

/-!
# Exact errors for incidence families satisfying the support formula of note 224

No discreteness of the space of parameters is assumed.
The input price equivalence concerns *all* complex subspaces.
-/
open StructureCompetition Set Filter Topology Module
noncomputable section
namespace SupportChoice

open scoped Classical

def active (V : Submodule ℂ (Vec Edge)) : Finset Edge :=
  Finset.univ.filter fun i => ∃ x ∈ V, x i ≠ 0

def coord (s : Finset Edge) : Submodule ℂ (Vec Edge) where
  carrier := face s
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    change x i + y i = 0
    rw [hx i hi,hy i hi,zero_add]
  smul_mem' := by
    intro c x hx i hi
    change c • x i = (0 : ℂ)
    rw [hx i hi,smul_zero]

theorem active_coord (s : Finset Edge) : active (coord s) ⊆ s := by
  intro i hi
  obtain ⟨_,x,hx,h⟩ := Finset.mem_filter.mp hi
  exact by_contra fun hnot => h (hx i hnot)

theorem within {s : Finset Edge} {V : Submodule ℂ (Vec Edge)} (h : active V ⊆ s) :
    (V : Set (Vec Edge)) ⊆ face s := by
  intro x hx i hi
  by_contra hne
  exact hi (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x,hx,hne⟩))

variable {B : Type} [TopologicalSpace B] [Nonempty B]
variable (U : B → Submodule ℂ (Vec Edge))

def Affordable (n b : ℕ) : Prop :=
  ∀ V : Submodule ℂ (Vec Edge), (∃ x, V ≤ U x) ↔ price (active V) n ≤ b

omit [TopologicalSpace B] in
theorem same_price {n b : ℕ} (hc : Affordable U n b) {A : Type} [Nonempty A]
    (M : A → Finset Edge) (he : ∀ s, price s n ≤ b ↔ ∃ a, s ⊆ M a)
    {j : ℕ} (hj : 1 ≤ j) : W (rows U) (test Edge) j = faceScore M j := by
  refine le_antisymm ?_ ?_
  · refine W_le_of_domination (fun a => face (M a)) (rows U)
      test_compact test_nonempty (fun a => face_ne _) ?_ hj
    intro a
    obtain ⟨x,hx⟩ := (hc (coord (M a))).mpr ((he _).mpr ⟨a,active_coord (M a)⟩)
    exact ⟨x, closure_mono (show face (M a) ⊆ rows U x from hx)⟩
  · refine W_le_of_domination (rows U) (fun a => face (M a))
      test_compact test_nonempty (fun x => ⟨0,(U x).zero_mem⟩) ?_ hj
    intro x
    obtain ⟨a,ha⟩ := (he _).mp ((hc (U x)).mp ⟨x,le_rfl⟩)
    exact ⟨a,closure_mono (within ha)⟩

def Exact (j : ℕ) (r : ℝ) : Prop :=
  W_R (out U) (test Edge) j = r ∧ W_M (out U) (test Edge) j = r ∧
  ∀ (D : Type) [TopologicalSpace D] (q : D → Pts U),
    Continuous q → Function.Surjective q →
    (Nonempty (ConnectedComponents (robustLocus (out U ∘ q))) →
       r ≤ W_R (out U ∘ q) (test Edge) j) ∧
    (Nonempty (ConnectedComponents (stableCore (out U ∘ q))) →
       r ≤ W_M (out U ∘ q) (test Edge) j)

theorem exact_low (hu : Upper U) (hf : (range U).Finite)
    {n : ℕ} (hn : 1 ≤ n) (hc : Affordable U n (1 + 3*n + 3*n^2))
    {j : ℕ} (hj : 1 ≤ j) : Exact U j (low j) := by
  rw [← score_low hj,← same_price U hc lowerFaces (fun s => price_low s hn) hj]
  exact minimum U hu hf test_compact test_nonempty hj

theorem exact_high (hu : Upper U) (hf : (range U).Finite)
    {n : ℕ} (hn : 1 ≤ n) (hc : Affordable U n (1 + 4*n + 3*n^2))
    {j : ℕ} (hj : 1 ≤ j) : Exact U j (high j) := by
  rw [← score_high hj,← same_price U hc upperFaces (fun s => price_high s hn) hj]
  exact minimum U hu hf test_compact test_nonempty hj

/-- Three entries at the lower price cannot reach the common optimum,
whereas two at the higher price attain it. -/
theorem strict_gap :
    high 1 = 1 ∧ low 2 = 1 ∧ low 3 < low 2 ∧ low 4 < low 3 ∧
    high 2 = low 4 ∧ high 2 < high 1 := by
  refine ⟨rfl,rfl,?_,?_,rfl,?_⟩
  · change Real.sqrt (2/3) < 1
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  · change Real.sqrt (1/2) < Real.sqrt (2/3)
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · change Real.sqrt (1/2) < 1
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end SupportChoice
