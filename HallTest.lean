module

public import Activity
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

open scoped Classical

variable {A : Finset (Dir E)} {V : Dict E m} {ε : ℝ}

def Recovers (V U : Dict E m) (ε : ℝ) :=
  ∃ τ : Equiv.Perm (Fin m), ∀ i, 1 - ε ≤ ⟪(U (τ i) : E), (V i : E)⟫

def capUnion (V : Dict E m) (ε : ℝ) (I : Finset (Fin m)) (u : Dir E) :=
  ∃ i ∈ I, 1 - ε ≤ ⟪(u : E), (V i : E)⟫

def slotsIn (U : Dict E m) (P : Dir E → Prop) :=
  Finset.univ.filter fun j => P (U j)

def needed (A : Finset (Dir E)) (m : ℕ) (P : Dir E → Prop) :=
  (A.filter P).card + if ∀ u, P u then m - A.card else 0

theorem hall (U V : Dict E m) (ε : ℝ) :
    Recovers V U ε ↔ ∀ I : Finset (Fin m), I.card ≤ (slotsIn U (capUnion V ε I)).card := by
  let T := fun i : Fin m =>
    Finset.univ.filter fun j => 1 - ε ≤ ⟪(U j : E), (V i : E)⟫
  have he (I : Finset (Fin m)) : slotsIn U (capUnion V ε I) = I.biUnion T := by
    ext j
    simp [slotsIn,capUnion,T]
  simp only [he]
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨τ,hτ⟩
    exact ⟨τ, τ.injective, fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ i⟩⟩
  rintro ⟨f,hf,ht⟩
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun i => (Finset.mem_filter.mp (ht i)).2⟩

theorem needed_le (P : Dir E → Prop) (hm : A.card ≤ m) (hu : ∀ u ∈ A, ∃ i, U i = u) :
    needed A m P ≤ (slotsIn U P).card := by
  by_cases h : ∀ u, P u
  · simp [needed,slotsIn,h,Finset.filter_eq_self.mpr (show ∀ u ∈ A, P u from fun u _ => h u)] <;> omega
  rw [needed,if_neg h,add_zero]
  refine Finset.card_le_card_of_surjOn U ?_
  intro u hu'
  obtain ⟨ha,hp⟩ := Finset.mem_filter.mp hu'
  obtain ⟨i,hi⟩ := hu _ ha
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ hp⟩,hi⟩

theorem sharp_padding [Nonempty (Dir E)] (P : Dir E → Prop) (hm : A.card ≤ m) :
    ∃ U : Dict E m, (∀ u ∈ A, ∃ i, U i = u) ∧ (slotsIn U P).card = needed A m P := by
  by_cases h : ∀ u, P u
  · obtain ⟨U,hU⟩ := pad A hm
    exact ⟨U,hU,by simp [slotsIn,needed,h,Finset.filter_eq_self.mpr (show ∀ u ∈ A, P u from fun u _ => h u)] <;> omega⟩
  have hw : ∃ w, ¬ P w := not_forall.mp h
  obtain ⟨w,hw⟩ := hw
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥A) (β := Fin m) (by simpa using hm)
  let U : Dict E m := Function.extend e (fun u : ↥A => u.val) (fun _ => w)
  have he (u : ↥A) : U (e u) = u.val := e.injective.extend_apply _ _ u
  have hU (u) (hu : u ∈ A) : ∃ i, U i = u := ⟨_, he ⟨u,hu⟩⟩
  refine ⟨U,hU, le_antisymm ?_ (needed_le P hm hU)⟩
  rw [needed, if_neg h, add_zero]
  have hI (j) (hj : j ∈ slotsIn U P) : ∃ u : ↥A, e u = j := by
    by_contra hn
    have ht : U j = w := Function.extend_apply' _ _ _ hn
    exact hw (ht ▸ (Finset.mem_filter.mp hj).2)
  have hj : ∀ j ∈ slotsIn U P, U j ∈ A := by
    intro j hj
    obtain ⟨u,rfl⟩ := hI _ hj
    rw [he]
    exact u.property
  refine Finset.card_le_card_of_injOn U ?_ ?_
  · intro j hj'
    exact Finset.mem_filter.mpr ⟨hj _ hj', (Finset.mem_filter.mp hj').2⟩
  intro i hi j hj' eq
  obtain ⟨u,rfl⟩ := hI _ hi
  obtain ⟨u',rfl⟩ := hI _ hj'
  rw [he,he] at eq
  exact congrArg e (Subtype.ext eq)

theorem finite_recovery [MeasurableSpace E] [BorelSpace E] [Nonempty (Dir E)] {μ : Measure E}
    (hl : 0 < lam) (hμ : Moment μ) (ha : ActiveRays lam μ A) (hm : A.card ≤ m)
    (V : Dict E m) (ε : ℝ) :
    (∀ U, Optimal lam μ U → Recovers V U ε) ↔
      ∀ I : Finset (Fin m), I.card ≤ needed A m (capUnion V ε I) := by
  have h := (finite_activity hl hμ ha hm).2
  constructor
  · intro hr I
    obtain ⟨U,hU,he⟩ := sharp_padding (capUnion V ε I) hm
    exact ((hall _ _ _).mp (hr U ((h U).1.mpr hU)) I).trans_eq he
  intro ht U hu
  exact (hall _ _ _).mpr fun I => (ht I).trans (needed_le _ hm ((h U).1.mp hu))

#print axioms finite_recovery
end Dictionary
