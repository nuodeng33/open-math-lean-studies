module

public import StructureCompetition.PencilSelection.Individual

/-!
# Three parallel products supply the specified plane

PENCIL-SELECTION.md §4 and PARALLEL-REPAIR.md §2. For the simultaneous
claim the intermediate discrepancy can stay in U * U. This permits
symmetric marks at any prescribed nonzero separation, with no guards
beyond the nonzero residual of the centered prefix.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable (P : Prefix) {F G : ℝ[X]}

theorem symmetric_mark {A W M N f g : ℝ[X]} {s : ℝ}
    (ha : A ∈ P.U) (hw : W ∈ P.U) (hf : f ∈ P.U) (hg : g ∈ P.U)
    (h : A*W-N-f*g ∈ P.V) (hm : M = A^2-f^2+C (s^2)*(W^2-g^2)) :
    mark P (P.T^2+P.T*(2*A)+M) (P.T*W+N) (2*s) := by
  have h₁ := P.U.add_mem ha (mul_C_mem s hw)
  have h₂ := P.U.add_mem hf (mul_C_mem s hg)
  apply mark_of_offsets P (P.U.add_mem h₁ h₂) (P.U.sub_mem h₁ h₂)
  rw [hm]
  convert mul_C_mem (-(2*s)) h using 1
  simp only [map_neg,map_mul,map_pow,map_ofNat]
  ring

theorem symmetric_pair (hh : P.h ≠ 0) (hf : F ∈ P.V * P.V) (hm : F.Monic)
    (hd : F.natDegree = 24) (hg : G ∈ P.V * P.V) (he : G.natDegree < 24) (s : ℝ) :
    ∃ F₁, F-F₁ ∈ P.U * P.U ∧ mark P F₁ G (2*s) ∧ mark P F₁ G (2*(-s)) := by
  obtain ⟨B,hB,M,hM,rfl⟩ := head_24 P hf hm hd
  obtain ⟨W,hW,N,hN,rfl⟩ := head_below_24 P hg he
  let A := C (1/2:ℝ) * B
  have hA : A ∈ P.U := mul_C_mem _ hB
  have ha : 2*A = B := half_mul B
  let S := P.U*P.U
  obtain ⟨f,hf,g,hg,h⟩ :=
    U_square_single P hh (S.sub_mem (mul_mem_mul hA hW) hN)
  let M₁ := A^2-f^2+C (s^2)*(W^2-g^2)
  have hs {p : ℝ[X]} (hp : p ∈ P.U) : p^2 ∈ S := by
    rw [pow_two]
    exact mul_mem_mul hp hp
  have hx : M₁ ∈ S := S.add_mem (S.sub_mem (hs hA) (hs hf))
    (mul_C_mem _ (S.sub_mem (hs hW) (hs hg)))
  refine ⟨P.T^2+P.T*(2*A)+M₁,?_,symmetric_mark P hA hW hf hg h rfl,
    symmetric_mark P hA hW hf hg h (by rw [neg_sq])⟩
  rw [ha,add_sub_add_left_eq_sub]
  exact S.sub_mem hM hx

theorem corrected_plane {F₁ : ℝ[X]} {s t : ℝ}
    (hs : s ≠ t) (ha : mark P F₁ G s) (hb : mark P F₁ G t)
    (hc : oneProduct P.V (F-F₁)) :
    ∃ S, Program P.V 3 S ∧ P.plane F G ≤ S := by
  let S := augment (P.plane F₁ G) (F-F₁)
  have h : P.V ≤ P.plane F₁ G := V_le_plane _ _ _
  have hi : P.plane F₁ G ≤ S := le_sup_left
  have hf : F ∈ S := by
    simpa only [sub_add_cancel] using S.add_mem
      (show F-F₁ ∈ S from new_mem _ _) (hi (plane_left _ _ _))
  exact ⟨S,program_extend (program_marks P hs ha hb) (oneProduct_mono hc h),
    plane_le P (h.trans hi) hf (hi (plane_right _ _ _))⟩

theorem simultaneously_three (hh : P.h ≠ 0) (hf : F ∈ P.V * P.V) (hm : F.Monic)
    (hd : F.natDegree = 24) (hg : G ∈ P.V * P.V) (he : G.natDegree < 24) :
    ∃ S, Program P.V 3 S ∧ P.plane F G ≤ S := by
  obtain ⟨F₁,hz,ha,hb⟩ := symmetric_pair P hh hf hm hd hg he 1
  obtain ⟨f,hf,g,hg,hx⟩ := U_square_single P hh hz
  exact corrected_plane P (by norm_num : (2:ℝ)*1 ≠ 2*(-1)) ha hb
    ⟨f,U_le_V P hf,g,U_le_V P hg,hx⟩

theorem simultaneously_seven (hh : P.h ≠ 0) (hf : F ∈ P.V * P.V) (hm : F.Monic)
    (hd : F.natDegree = 24) (hg : G ∈ P.V * P.V) (he : G.natDegree < 24) :
    ∃ S, Program initial 7 S ∧ P.plane F G ≤ S := by
  obtain ⟨S,hS,hsub⟩ := simultaneously_three P hh hf hm hd hg he
  exact ⟨S,compose_program (program_V P) hS,hsub⟩

end
end StructureCompetition.PencilSelection
