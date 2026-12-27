module

public import RankCompetition.NR01.TransferTenMatch
public import RankCompetition.NR01.GaleTenOrder39

/-!
The five-dimensional realization from a ten-factor slack factorization meets the deletion and packet conditions on the same labeled family.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open CapGeometry Slice

structure Frame (A : Family) : Prop where
  complete : ∀ X ∈ A, X.card = 5
  move : ∀ X ∈ A, ∀ k ∈ X, ∃ Z ∈ A, arrow X k Z
  unique : ∀ X ∈ A, ∀ k, ∀ Z ∈ A, ∀ T ∈ A, arrow X k Z → arrow X k T → Z = T

theorem frame {n : ℕ} [NeZero n] (C : Scene n) (π : Equiv.Perm Label) :
    Frame (C.family π) := by
  constructor
  · intro X hX
    obtain ⟨x,rfl⟩ := C.unmask π hX
    rw [Scene.mask,card_image_of_injective _ π.injective,C.five]
  · intro X hX k hk
    obtain ⟨x,rfl⟩ := C.unmask π hX
    obtain ⟨i,rfl⟩ := π.surjective k
    exact ⟨_,C.mask_mem π (C.pivot x i),
      (C.arrow_iff π _ _ _).mpr ⟨(C.mem_mask π _ _).mp hk,rfl⟩⟩
  intro X hX k Z hZ T hT h h'
  obtain ⟨x,rfl⟩ := C.unmask π hX
  obtain ⟨z,rfl⟩ := C.unmask π hZ
  obtain ⟨t,rfl⟩ := C.unmask π hT
  obtain ⟨i,rfl⟩ := π.surjective k
  exact congrArg (C.mask π) (((C.arrow_iff π _ _ _).mp h).2.trans
    ((C.arrow_iff π _ _ _).mp h').2.symm)

/-- Both the odd-order tests and the deletion rules use this same
realization. Relabeling is chosen by the deletion theorem. -/
theorem reduce39 (h : Factors (slack 39) 10) :
    ∃ (F : ℕ) (p : Fin 276) (S : Finset (Seat p)) (H : Family),
      Allowed F p S ∧ (maskSets p.val (maskOf S)).card = F ∧
      Frame (maskSets p.val (maskOf S)) ∧ Rules39 (maskSets p.val (maskOf S)) H := by
  obtain ⟨C⟩ := scene (by decide : 39 ≤ 39) h
  obtain ⟨π,p,S,he,hs⟩ := capped C.generic C.pos C.no_ray C.dim C.enough
  obtain ⟨H,hH⟩ := C.rules39 π fun i => (by decide : 12 ≤ 14).trans
    (large C.generic C.pos C.no_ray C.dim C.enough i)
  refine ⟨_,p,S,H,hs,?_⟩
  rw [← he]
  exact ⟨C.family_size π,frame C π,hH⟩

end RankCompetition.NR01.Odd.Ten.Verify
