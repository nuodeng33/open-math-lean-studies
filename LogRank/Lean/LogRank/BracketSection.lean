module

public import LogRank.BracketFace

/-! Coordinate sections and a list of at most dimension many
columns that distinguish the zero vector in the score space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


def slice (W : Submodule ℝ (Y → ℝ)) (i : Y) :=
  W ⊓ (LinearMap.proj i : (Y → ℝ) →ₗ[ℝ] ℝ).ker

theorem sliced (i : Y) : v ∈ slice W i ↔ v ∈ W ∧ v i = 0 := Iff.rfl

theorem drop [Finite Y] (hv : v ∈ W) {i : Y} (hi : v i ≠ 0) :
    finrank ℝ (slice W i) < finrank ℝ W := by
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_not_ge inf_le_left
  intro hh
  exact hi ((sliced i).mp (hh hv)).2

def separates (S : Finset Y) (W : Submodule ℝ (Y → ℝ)) :=
  ∀ v ∈ W, (∀ i ∈ S, v i = 0) → v = 0

theorem exists_sensor [Finite Y] (W : Submodule ℝ (Y → ℝ)) :
    ∃ S : Finset Y, S.card ≤ finrank ℝ W ∧ separates S W := by
  induction W using (measure fun U : Submodule ℝ (Y → ℝ) => finrank ℝ U).wf.induction with
  | h W ih =>
    by_cases h : ∀ v ∈ W, ∀ i, v i = 0
    · exact ⟨∅,by simp,fun v hv _ => funext (h v hv)⟩
    push Not at h
    obtain ⟨v,hv,i,hi⟩ := h
    have hl := drop hv hi
    obtain ⟨S,hS,hb⟩ := ih (slice W i) hl
    refine ⟨insert i S,(card_insert_le ..).trans (by omega),?_⟩
    intro w hw hz
    exact hb w ((sliced i).mpr ⟨hw,hz i (mem_insert_self ..)⟩)
      (fun j hj => hz j (mem_insert_of_mem hj))

theorem separates.mono (h : separates S W) (hs : S ⊆ P) (hw : W' ≤ W) :
    separates P W' :=
  fun u hu he => h u (hw hu) fun i hi => he i (hs hi)

end LogRank.Bracket
