module

public import RankCompetition.NR01.ShadowHexPair

/-!
# Propagation of the transverse tip pattern to all directions
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Belt

variable {S : Finset I} (F : FiveSlice W b) (D : Belt W b S 6) {u k : I}

variable {l n : I}

theorem paired_aligned (hi : F.Isolated) (h : D.Aligned F k l n u) :
    (D.paired F hi h.main).Aligned F (D.d 2) l n (D.d 4) := by
  have hl : l ∈ S := h.second.member
  have hn : n ∈ S := h.third.member
  refine (D.paired F hi h.main).align_fixed F hi (D.paired_plus F hi h.main)
    (mem_insert_of_mem (mem_erase.mpr ⟨h.kl.symm,hl⟩))
    (mem_insert_of_mem (mem_erase.mpr ⟨h.kn.symm,hn⟩))
    (fun e => D.off _ (e.symm ▸ hl)) (fun e => D.off _ (e.symm ▸ hn)) h.ln ?_
  apply ((D.paired F hi h.main).mem_starts F).mpr
  exact ((D.mem_starts F).mp (show 1 ∈ D.starts F n from D.shift_ear F hi h.third)).symm

theorem rotated_plus (hi : F.Isolated) (h : D.Aligned F k l n u) :
    (D.rotate 2).Plus F l u := by
  apply ((D.rotate 2).classified F h.second hi).resolve_right
  intro h'
  have h1 : D.tip F l 1 = D.d 4 := (D.paired_aligned F hi h).second.zero
  have h2 : D.tip F l 1 = D.d 5 := h'.two
  exact (by decide : (4 : Fin 6) ≠ 5) (D.injective (h1.symm.trans h2))

theorem shift_aligned (hi : F.Isolated) (h : D.Aligned F k l n u) :
    (D.rotate 2).Aligned F l n k u := by
  exact ⟨D.rotated_plus F hi h,⟨h.third.member,(D.rotate 2).rotate_spare _ h.second.spare,
    h.third.zero,h.third.one⟩,⟨h.main.member,(D.rotate 2).rotate_spare _ h.second.spare,
    h.main.zero,h.main.one⟩,h.ln,h.kl.symm,h.kn.symm⟩

theorem third_tip (hi : F.Isolated) (h : D.Aligned F k l n u) :
    D.tip F n 0 = D.d 3 :=
  ((D.rotate 2).rotated_plus F hi (D.shift_aligned F hi h)).two

theorem cross_tip (hi : F.Isolated) (h : D.Aligned F k l n u) :
    F.add (D.out F k 2) n = D.d 1 :=
  (D.paired F hi h.main).third_tip F hi (D.paired_aligned F hi h)


end Belt
end RankCompetition.NR01.Odd.Slice
