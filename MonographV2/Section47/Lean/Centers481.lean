import Image481

/-! Filtration by relative skeleta. Each layer removes one point per
open simplex outside the marked degree-drop subcomplex. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V]

variable (r : Mark481 V)

def footprint481 (P : Plane) := face481 (bary481 r P)

def drop481 := {P : Plane | P.val ∈ DropLocusUnion}

def level481 (k : ℕ) := {P : Plane | P ∈ drop481 ∨ (footprint481 r P).card ≤ k}

theorem level_zero481 : level481 r 0 = drop481 := by
  ext P
  have p : 0 < (footprint481 r P).card :=
    Finset.card_pos.mpr (face_ne481 (bary_simplex481 r P))
  exact or_iff_left p.not_ge

theorem level_top481 : level481 r 26 = univ := by
  apply eq_univ_of_forall
  intro P
  right
  exact (face_bound481 r (bary_body481 r P)).trans
    (Nat.succ_le_succ dimension_Omega_le_25.2.2.2.2.2.2)

theorem small_drops481 {P Q : Plane} (hd : P ∈ drop481)
    (e : footprint481 r Q ⊆ footprint481 r P) : Q ∈ drop481 :=
  (bary_drop481 r Q).mp (face_body481 r ((bary_drop481 r P).mpr hd) (bary_simplex481 r Q) e)

def Centers481 (k : ℕ) (T : Set Plane) : Prop :=
  (∀ c ∈ T, c ∉ drop481 ∧ (footprint481 r c).card = k+1) ∧
  InjOn (footprint481 r) T ∧
  ∀ x : Plane, x ∉ drop481 → (footprint481 r x).card = k+1 →
    ∃ c ∈ T, footprint481 r c = footprint481 r x

namespace Centers481
variable {r} {k : ℕ} {T : Set Plane} (C : Centers481 r k T)
include C

theorem finite : T.Finite :=
  Set.Finite.of_injOn (Set.mapsTo_univ _ _) C.2.1 Set.finite_univ

theorem points : T ⊆ level481 r (k+1) :=
  fun _ hc => Or.inr (C.1 _ hc).2.le

theorem below : level481 r k ⊆ level481 r (k+1) \ T := by
  intro x h
  rcases h with d|h
  · exact ⟨Or.inl d,fun p => (C.1 _ p).1 d⟩
  refine ⟨Or.inr (h.trans k.le_succ),?_⟩
  intro p
  exact (Nat.not_succ_le_self k) ((C.1 _ p).2.ge.trans h)

theorem contains {c x : Plane} (hc : c ∈ T) (h : x ∈ level481 r (k+1))
    (s : footprint481 r c ⊆ footprint481 r x) :
    x ∉ drop481 ∧ footprint481 r c = footprint481 r x := by
  have n : x ∉ drop481 := fun d => (C.1 _ hc).1 (small_drops481 r d s)
  exact ⟨n,Finset.eq_of_subset_of_card_le s ((h.resolve_left n).trans (C.1 _ hc).2.ge)⟩

theorem omit_centers {x : Plane} (hx : x ∈ level481 r (k+1))
    (no : ∀ c ∈ T, ¬ footprint481 r c ⊆ footprint481 r x) :
    x ∈ level481 r k := by
  by_cases d : x ∈ drop481
  · exact Or.inl d
  have b := hx.resolve_left d
  right
  by_contra h
  obtain ⟨c,hc,e⟩ := C.2.2 x d (by omega)
  exact no c hc (le_of_eq e)

end Centers481

#print axioms level_zero481
#print axioms level_top481
#print axioms small_drops481
#print axioms Centers481.contains
#print axioms Centers481.omit_centers
end
end MultiplicationBudget.DropUnion.Twisted481
