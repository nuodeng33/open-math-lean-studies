module

public import MAISO2Rational
public import MAISO2Floor

@[expose] public section

/-! Link to the paper's real-simplex maximum D(C) and rational
scalar task policies. Masks may have different outcome alphabets.
The input array is the list of deterministic profile advantages. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}
open MAIS.O2.Sparse
variable {P B : Type} [Fintype P] [Fintype B] {W : B → Type} [∀ b, Fintype (W b)]

abbrev Ask (P : Type) [Fintype P] (W : B → Type) := Σ b, tasks P × W b
abbrev MatrixData (K : G → Type) (P : Type) (W : B → Type) :=
  ∀ i, Table (K i) → ∀ b, P → W b → ℝ

def advantage (A : MatrixData K P W) (b : B) (p : P → ℝ) (i : G)
    (x : Table (K i)) (w : W b) := ∑ j, p j * A i x b j w

def responses (π : Policy (Ask P W)) (b : B) (t : tasks P) (w : W b) : ℝ :=
  (π ⟨b,t,w⟩).val

def legal (A : MatrixData K P W) (δ : ℝ) (π : Policy (Ask P W)) (i : G)
    (x : Table (K i)) : Prop :=
  ∀ b (t : tasks P), r (advantage A b t.val i x) (responses π b t) ≤ δ

def experiment (N : Family K) (A : MatrixData K P W) (δ : ℝ) : Law (Ask P W) K :=
  fun i => {z | z.2 ∈ N i ∧ legal A δ z.1 i z.2}

def atTask (A : MatrixData K P W) (C : Family K) (b : B) (p : P → ℝ) :=
  sInf {t : ℝ | ∃ z ∈ cube (W b), ∀ i, ∀ x ∈ C i, r (advantage A b p i x) z ≤ t}

def commonCosts (A : MatrixData K P W) (C : Family K) :=
  {t : ℝ | ∃ b, ∃ p ∈ stdSimplex ℝ P, atTask A C b p = t}

def D (A : MatrixData K P W) (C : Family K) := sSup (commonCosts A C)

abbrev Models (C : Family K) := Σ i, ↥(C i)

def rows (A : MatrixData K P W) (C : Family K) (b : B) : Models C → P → W b → ℝ :=
  fun m => A m.1 m.2.val b

variable {A : MatrixData K P W} {C N : Family K} {δ : ℝ}

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem model_finite (hc : small C) : Finite (Models C) := by
  haveI (i : G) : Finite (C i) := by
    obtain ⟨x,y,hxy⟩ := hc i
    exact ((finite_singleton y |>.insert x).subset hxy).to_subtype
  unfold Models
  infer_instance

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype B] in
theorem task_eq (A : MatrixData K P W) (C : Family K) [Fintype (Models C)]
    (b : B) (p : P → ℝ) :
    atTask A C b p = J (mix (rows A C b) p) Finset.univ := by
  unfold atTask J
  congr 1
  ext t
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z,hz,fun m _ => h m.1 m.2 m.2.property⟩
  · rintro ⟨z,hz,h⟩
    exact ⟨z,hz,fun i x hx => h ⟨i,x,hx⟩ (Finset.mem_univ _)⟩

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem D_max [Nonempty B] [Nonempty P] (A : MatrixData K P W)
    (hc : small C) (hn : active C) : IsGreatest (commonCosts A C) (D A C) := by
  letI := model_finite hc
  letI : Fintype (Models C) := Fintype.ofFinite _
  obtain ⟨i,x,hx⟩ := hn
  letI : Nonempty (Models C) := ⟨⟨i,x,hx⟩⟩
  have h (b : B) : ∃ p ∈ stdSimplex ℝ P, ∀ q ∈ stdSimplex ℝ P,
      atTask A C b q ≤ atTask A C b p := by
    obtain ⟨p,hp,_,hm,_⟩ := theorem1 (rows A C b)
    exact ⟨p,hp,fun q hq => by rw [task_eq,task_eq]; exact hm hq⟩
  choose p hp hmax using h
  obtain ⟨b,_,hb⟩ := Finset.univ.exists_max_image (fun b => atTask A C b (p b))
    Finset.univ_nonempty
  have hg : IsGreatest (commonCosts A C) (atTask A C b (p b)) := by
    refine ⟨⟨b,p b,hp b,rfl⟩,?_⟩
    rintro z ⟨c,q,hq,rfl⟩
    exact (hmax c q hq).trans (hb c (Finset.mem_univ _))
  rwa [D,hg.csSup_eq]

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem compatible_iff [Nonempty B] [Nonempty P] (A : MatrixData K P W)
    (N : Family K) (δ : ℝ) (hc : small C) (hn : active C) :
    (∃ π, C ≤ fiber (experiment N A δ) π) ↔ C ≤ N ∧ D A C ≤ δ := by
  letI := model_finite hc
  letI : Fintype (Models C) := Fintype.ofFinite _
  obtain ⟨i,x,hx⟩ := hn
  letI : Nonempty (Models C) := ⟨⟨i,x,hx⟩⟩
  have hD := D_max A hc ⟨i,x,hx⟩
  constructor
  · rintro ⟨π,hπ⟩
    refine ⟨fun j y hy => (hπ j hy).1,?_⟩
    obtain ⟨b,p,hp,he⟩ := hD.1
    rw [← he,task_eq]
    refine (common_iff (rows A C b) δ).mp ⟨responses π b,?_⟩ p hp
    intro t
    refine ⟨⟨fun w => (π ⟨b,t,w⟩).property.1,fun w => (π ⟨b,t,w⟩).property.2⟩,?_⟩
    exact fun m => (hπ m.1 m.2.property).2 b t
  · rintro ⟨hs,hd⟩
    have hg (b : B) : Common (rows A C b) δ := by
      refine (common_iff (rows A C b) δ).mpr ?_
      intro p hp
      rw [← task_eq]
      exact (hD.2 ⟨b,p,hp,rfl⟩).trans hd
    unfold Common at hg
    choose f hf using hg
    let π : Policy (Ask P W) := fun ⟨b,t,w⟩ =>
      ⟨f b t w,(hf b t).1.1 w,(hf b t).1.2 w⟩
    exact ⟨π,fun j y hy => ⟨hs j hy,fun b t => (hf b t).2 ⟨j,y,hy⟩⟩⟩

#print axioms D_max
#print axioms compatible_iff

end
end MAIS.O2.Radius
