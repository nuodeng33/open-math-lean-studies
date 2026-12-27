import GaugeChart
import SevenTransitionInputs

/-! Lift both chamber counts to the original coefficients. Each counted mark solves
the physical equations. Its shape is read from the degree-twenty factor itself. -/
namespace MF25.OrdinaryGauge
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open MF25.Crossing44 Set Filter Topology Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

def marksIn (y : Center) (τ : ℝ) (U : Set Marks45.Chart) (P : Ambient) :=
  {z | z ∈ U ∧ Fitted y τ P z}

def physicalShape (y : Center) (τ : ℝ) (z : Marks45.Chart) : Fin 4 → ℝ :=
  fun i => entry y.a y.b y.c (Marks45.shapeSlot i) (Marks45.G y.t (C τ*X) z)

theorem physicalShape_eq (y : Center) (τ : ℝ) :
    physicalShape y τ = Marks45.shape (y.tableAt τ) := by
  funext z i
  exact (Marks45.shape_physical y.a y.b y.c τ z i).symm

def FullCount (U : Set Marks45.Chart) (y : Center) (τ : ℝ) (σ : Signs) (P : Ambient) :=
  let A := marksIn y τ U P
  (physicalShape y τ '' A).Finite ∧ (physicalShape y τ '' A).ncard = bits σ ∧
    ∀ z ∈ A, z.2.2.2.2 ≠ 0

def outerHall (y : Center) (S : Params → Transition45.Shape) (w : Cubic)
    (ρ τ : ℝ) (σ : Signs) :=
  pushed y τ '' hall S (along0 w) ρ τ σ

def ActualRegions (U : Set Marks45.Chart) (y : Center) (S : Params → Transition45.Shape)
    (w : Cubic) (ρ τ : ℝ) (σ : Signs) :=
  let H := outerHall y S w ρ τ σ
  let R := region S (τ,along0 w) ρ σ
  IsOpen H ∧ IsConnected H ∧ edge y τ w (path S (along0 w) τ) ∈ closure H ∧
    (∀ P ∈ H, (marksIn y τ U P).ncard = bits σ) ∧
    (∃ A ⊆ H, IsOpen A ∧ H ⊆ closure A ∧ ∀ P ∈ A, FullCount U y τ σ P) ∧
    IsOpen R ∧ IsConnected R ∧ path S (along0 w) τ ∈ closure R ∧
    (∀ x ∈ R, (marksIn y τ U (edge y τ w x)).ncard = bits σ) ∧
    ∃ E ⊆ R, IsOpen E ∧ R ⊆ closure E ∧ ∀ x ∈ E, FullCount U y τ σ (edge y τ w x)

def OriginalHalls (U : Set Marks45.Chart) (y : Center) (w : Cubic)
    (W S : Params → Transition45.Shape) (b : Family Marks45.Chart)
    (ρ τ : ℝ) (ht : τ ≠ 0) :=
  let P := edge y τ w (path S (along0 w) τ)
  let q := place τ (pulled y τ ht P)
  W q = 0 ∧
  (∀ i, b (ordinary i) () q ∈ marksIn y τ U P) ∧
  (∀ i j : Signs, i ≠ j →
    Disjoint (outerHall y S w ρ τ i) (outerHall y S w ρ τ j) ∧
    Disjoint (region S (τ,along0 w) ρ i) (region S (τ,along0 w) ρ j) ∧
    ∀ Q ∈ outerHall y S w ρ τ i, chamber i (W (place τ (pulled y τ ht Q)))) ∧
  ∀ σ : Signs, ActualRegions U y S w ρ τ σ

theorem marksIn_eq (U : Set Marks45.Chart) (y : Center) {τ : ℝ} (ht : τ ≠ 0)
    (P : Ambient) :
    marksIn y τ U P = validFiber U (Sys y) validChart (place τ (pulled y τ ht P)) := by
  have hm := congrArg active_split.symm (read_slots y ht P)
  rw [active_split.symm_apply_apply] at hm
  ext z
  change (z ∈ U ∧ Marks45.Strict z ∧
      Marks45.model (y.tableAt τ) z = active y.a y.b y.c τ (reduced P)) ↔
    (z ∈ U ∧ Marks45.Strict z ∧
      Marks45.model (y.tableAt τ) z -
        active_split.symm ((pulled y τ ht P).1.2,(pulled y τ ht P).2) = 0)
  rw [hm,sub_eq_zero]

theorem marksIn_pushed (U : Set Marks45.Chart) (y : Center) {τ : ℝ} (ht : τ ≠ 0)
    (a : Along × Transition45.Shape) :
    marksIn y τ U (pushed y τ a) = validFiber U (Sys y) validChart (place τ a) := by
  rw [marksIn_eq U y ht,pulled_pushed]

theorem fullCount_pushed (U : Set Marks45.Chart) (y : Center) {τ : ℝ} (ht : τ ≠ 0)
    (σ : Signs) (a : Along × Transition45.Shape)
    (hc : Counted U (Sys y) validChart (Shp y) positionProduct σ (place τ a)) :
    FullCount U y τ σ (pushed y τ a) := by
  unfold FullCount
  rw [marksIn_pushed U y ht,physicalShape_eq]
  exact hc

theorem carryRegions (U : Set Marks45.Chart) (y : Center) (w : Cubic)
    (S : Params → Transition45.Shape) (ρ τ : ℝ) (ht : τ ≠ 0) (σ : Signs)
    (ha : allRegions U (Sys y) validChart (Shp y) positionProduct S (along0 w) ρ τ σ) :
    ActualRegions U y S w ρ τ σ := by
  obtain ⟨op,co,cl,n,⟨A,sub,opA,dense,g⟩,op',co',cl',n',⟨E,sub',opE,dense',g'⟩⟩ := ha
  have hop {B : Set (Along × Transition45.Shape)} (h : IsOpen B) :
      IsOpen (pushed y τ '' B) :=
    (ordinaryHomeo y ht).symm.isOpen_image_of_subset_source h (subset_univ _)
  have hc : Continuous (pushed y τ) :=
    continuous_iff_continuousAt.mpr fun a => (pushed_analytic y τ a).continuousAt
  refine ⟨hop op,co.image _ hc.continuousOn,?_,?_,
    ⟨pushed y τ '' A,image_mono sub,hop opA,?_,?_⟩,
    op',co',cl',?_,⟨E,sub',opE,dense',?_⟩⟩
  · rw [← pushed_edge y ht]
    exact mem_closure_image hc.continuousAt cl
  · rintro _ ⟨a,h,rfl⟩
    rw [marksIn_pushed U y ht]
    exact n a h
  · rintro _ ⟨a,h,rfl⟩
    exact mem_closure_image hc.continuousAt (dense h)
  · rintro _ ⟨a,h,rfl⟩
    exact fullCount_pushed U y ht σ a (g a h)
  · intro x hx
    rw [← pushed_edge y ht,marksIn_pushed U y ht]
    exact n' x hx
  intro x hx
  rw [← pushed_edge y ht]
  exact fullCount_pushed U y ht σ _ (g' x hx)

theorem carry_conclusion (U : Set Marks45.Chart) (y : Center) (w : Cubic)
    (W S : Params → Transition45.Shape) (b : Family Marks45.Chart) (ρ : ℝ)
    (h : LocalConclusion U (Sys y) validChart (Shp y) positionProduct (along0 w) W S b ρ) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ ht : τ ≠ 0, OriginalHalls U y w W S b ρ τ ht := by
  filter_upwards [h] with τ hτ
  obtain ⟨he,hb,hd,hr⟩ := hτ
  intro ht
  unfold OriginalHalls
  simp only [pulled_edge y ht]
  refine ⟨he,?_,?_,fun σ => carryRegions U y w S ρ τ ht σ (hr σ)⟩
  · intro i
    rw [marksIn_eq U y ht,pulled_edge]
    exact hb i
  intro i j ne
  obtain ⟨hi,hj,hw⟩ := hd i j ne
  refine ⟨disjoint_left.mpr ?_,hj,?_⟩
  · rintro _ ⟨a,ha,rfl⟩ ⟨d,hD,e⟩
    have hd' : d = a := (Function.LeftInverse.injective (pulled_pushed y ht)) e
    exact disjoint_left.mp hi ha (hd' ▸ hD)
  rintro _ ⟨a,ha,rfl⟩
  rw [pulled_pushed]
  exact hw a ha

theorem every_ordinary_in_hall (U : Set Marks45.Chart) (y : Center)
    (S : Params → Transition45.Shape) (w : Cubic) (ρ τ : ℝ) (ht : τ ≠ 0) (σ : Signs)
    (h : ActualRegions U y S w ρ τ σ) {P : Ambient} (hp : P ∈ outerHall y S w ρ τ σ) :
    (make P).natDegree = 44 ∧
      ∃ R, PencilSelection.Program PencilSelection.initial 7 R ∧ make P ∈ R := by
  have hn := h.2.2.2.1 P hp
  have ne : (marksIn y τ U P).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem,Set.ncard_empty] at hn
    unfold bits at hn
    omega
  obtain ⟨z,hz⟩ := ne
  have pos : 0 < P 44 := by
    obtain ⟨a,_,rfl⟩ := hp
    exact pushed_positive y τ a
  exact ordinary_program (y:=y) (z:=z) ht pos.ne' hz.2

#print axioms physicalShape_eq
#print axioms marksIn_eq
#print axioms carry_conclusion
#print axioms every_ordinary_in_hall
end
end MF25.OrdinaryGauge
