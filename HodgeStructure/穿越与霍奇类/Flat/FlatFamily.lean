import FlatArc

/-! The same family gives every simultaneous test, at arbitrary jet depth. -/
open PowerSeries Finset SpectralMenu
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

namespace FlatMotion

variable {M N L : ℕ} (F : Fin M → Finset (Fin N)) (b : ℕ)

theorem row_eq (j : Fin M) (i : Fin N) :
    fixed F b (ray (slope j)) i ↔ i ∈ F j := by
  rw [fixed_iff]
  constructor
  · rintro ⟨k,hk,h⟩
    rw [← same _ h (ray_zero (slope j))]
    exact hk
  · exact fun hi => ⟨j,hi,ray_zero _⟩

theorem dominated (hM : 0 < M) (p : Germ) :
    ∃ j, ∀ i, fixed F b p i → i ∈ F j := by
  by_cases h : ∃ j : Fin M, eqn p (slope j) = 0
  · obtain ⟨j,hj⟩ := h
    refine ⟨j, fun i hi => ?_⟩
    obtain ⟨k,hk,h⟩ := (fixed_iff F b p i).mp hi
    rw [← same _ h hj]
    exact hk
  · refine ⟨⟨0,hM⟩, fun i hi => ?_⟩
    obtain ⟨j,_,hj⟩ := (fixed_iff F b p i).mp hi
    exact False.elim (h ⟨j,hj⟩)

theorem possible (hM : 0 < M) (I : Finset (Fin N)) :
    (∃ p, ∀ i ∈ I, test F b p i = 0) ↔ ∃ j, I ⊆ F j := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨j,hj⟩ := dominated F b hM p
    exact ⟨j,fun i hi => hj i (hp i hi)⟩
  · rintro ⟨j,hj⟩
    exact ⟨ray (slope j),fun i hi => (row_eq F b j i).mpr (hj hi)⟩

variable (A : Fin L → Finset (Fin N))

/-- A request may specify any collection of simultaneous tests. -/
def meets (p : Germ) (u : Fin L) : Prop :=
  ∀ i ∈ A u, test F b p i = 0

theorem requests_closed (u : Fin L) : IsClosed {p | meets F b A p u} := by
  have h : {p | meets F b A p u} = ⋂ i, ⋂ (_ : i ∈ A u), {p | fixed F b p i} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, meets, fixed]
  rw [h]
  exact isClosed_iInter (fun i => isClosed_iInter (fun _ => closed F b i))

theorem menu (hM : 0 < M) (j : ℕ) :
    Covers (meets F b A) j ↔ Covers (fun r u => A u ⊆ F r) j := by
  constructor
  · rintro ⟨T,ht,hc,h⟩
    choose g hg using dominated F b hM
    refine ⟨T.image g, ht.image _, card_image_le.trans hc, fun u => ?_⟩
    obtain ⟨p,hp,he⟩ := h u
    exact ⟨g p,mem_image_of_mem _ hp, fun i hi => hg p i (he i hi)⟩
  · rintro ⟨T,ht,hc,h⟩
    refine ⟨T.image (fun r => ray (slope r)),ht.image _,card_image_le.trans hc, fun u => ?_⟩
    obtain ⟨r,hr,he⟩ := h u
    exact ⟨ray (slope r),mem_image_of_mem _ hr, fun i hi => (row_eq F b r i).mpr (he hi)⟩

theorem intrinsic (hM : 0 < M) (hL : 0 < L) {j : ℕ} (hj : 0 < j) :
    Intrinsic (meets F b A) j (if Covers (fun r u => A u ⊆ F r) j then 0 else 1) :=
  intrinsic_of_iff _ hL hj (requests_closed F b A) (menu F b A hM j)

end FlatMotion
end