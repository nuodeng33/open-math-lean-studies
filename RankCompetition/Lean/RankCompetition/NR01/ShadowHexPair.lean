module

public import RankCompetition.NR01.ShadowHexAlign

/-!
# The second hexagon in a transverse three-face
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


def paired (hi : F.Isolated) (h : D.Plus F k u) :
    Belt W b (insert (D.d 2) (S.erase k)) 6 where
  d := ![D.d 5,D.d 3,k,D.d 1,u,D.d 0]
  pt := ![D.out F k 2,D.pt 2,D.pt 1,D.out F k 1,(D.remaining F h.toInitial hi).choose,D.out F k 5]
  lo := by decide
  hi := by decide
  size := D.face_size h.member _
  off := by
    intro r
    fin_cases r
    · exact D.off_other k (by decide : (5 : Fin 6) ≠ 2)
    · exact D.off_other k (by decide : (3 : Fin 6) ≠ 2)
    · exact D.off_inc h.member _
    · exact D.off_other k (by decide : (1 : Fin 6) ≠ 2)
    · exact D.no_extra k h.spare _
    · exact D.off_other k (by decide : (0 : Fin 6) ≠ 2)
  injective := by
    have dk (r : Fin 6) : D.d r ≠ k := fun e => D.off _ (e.symm ▸ h.member)
    have ku : k ≠ u := fun e => h.spare.1 (e ▸ h.member)
    intro a c he
    fin_cases a <;> fin_cases c
    · rfl
    · exact ((D.injective.ne (by decide : (5 : Fin 6) ≠ 3)) he).elim
    · exact ((dk 5) he).elim
    · exact ((D.injective.ne (by decide : (5 : Fin 6) ≠ 1)) he).elim
    · exact ((h.spare.2 5) he).elim
    · exact ((D.injective.ne (by decide : (5 : Fin 6) ≠ 0)) he).elim
    · exact ((D.injective.ne (by decide : (3 : Fin 6) ≠ 5)) he).elim
    · rfl
    · exact ((dk 3) he).elim
    · exact ((D.injective.ne (by decide : (3 : Fin 6) ≠ 1)) he).elim
    · exact ((h.spare.2 3) he).elim
    · exact ((D.injective.ne (by decide : (3 : Fin 6) ≠ 0)) he).elim
    · exact ((dk 5).symm he).elim
    · exact ((dk 3).symm he).elim
    · rfl
    · exact ((dk 1).symm he).elim
    · exact (ku he).elim
    · exact ((dk 0).symm he).elim
    · exact ((D.injective.ne (by decide : (1 : Fin 6) ≠ 5)) he).elim
    · exact ((D.injective.ne (by decide : (1 : Fin 6) ≠ 3)) he).elim
    · exact ((dk 1) he).elim
    · rfl
    · exact ((h.spare.2 1) he).elim
    · exact ((D.injective.ne (by decide : (1 : Fin 6) ≠ 0)) he).elim
    · exact ((h.spare.2 5).symm he).elim
    · exact ((h.spare.2 3).symm he).elim
    · exact (ku.symm he).elim
    · exact ((h.spare.2 1).symm he).elim
    · rfl
    · exact ((h.spare.2 0).symm he).elim
    · exact ((D.injective.ne (by decide : (0 : Fin 6) ≠ 5)) he).elim
    · exact ((D.injective.ne (by decide : (0 : Fin 6) ≠ 3)) he).elim
    · exact ((dk 0) he).elim
    · exact ((D.injective.ne (by decide : (0 : Fin 6) ≠ 1)) he).elim
    · exact ((h.spare.2 0) he).elim
    · rfl
  act := by
    intro r
    fin_cases r
    · change active (D.out F k 2).val = insert (D.d 5) (insert (D.d 3) _)
      rw [D.out_act F h.member,h.two,insert_comm (D.d 2)]
      rfl
    · change active (D.pt 2).val = insert (D.d 3) (insert k _)
      rw [D.side_active h.member,insert_comm (D.d 2),insert_comm k]
      rfl
    · change active (D.pt 1).val = insert k (insert (D.d 1) _)
      exact D.side_active h.member 1
    · change active (D.out F k 1).val = insert (D.d 1) (insert u _)
      rw [D.out_act F h.member,h.one,insert_comm u]
      rfl
    · exact (D.remaining F h.toInitial hi).choose_spec.2
    change active (D.out F k 5).val = insert (D.d 0) (insert (D.d 5) _)
    rw [D.out_act F h.member,h.five,insert_comm (D.d 2),insert_comm (D.d 2),insert_comm (D.d 5)]
    rfl

theorem paired_spare (hi : F.Isolated) (h : D.Plus F k u) :
    (D.paired F hi h).spare (D.d 4) := by
  refine ⟨D.off_other k (by decide),?_⟩
  intro r
  fin_cases r
  · exact D.injective.ne (by decide : (5 : Fin 6) ≠ 4)
  · exact D.injective.ne (by decide : (3 : Fin 6) ≠ 4)
  · exact fun e => D.off 4 ((show k = D.d 4 from e) ▸ h.member)
  · exact D.injective.ne (by decide : (1 : Fin 6) ≠ 4)
  · exact (h.spare.2 4).symm
  exact D.injective.ne (by decide : (0 : Fin 6) ≠ 4)

theorem paired_zero (hi : F.Isolated) (h : D.Plus F k u) :
    (D.paired F hi h).tip F (D.d 2) 0 = D.d 4 := by
  have he : 3 ∈ D.starts F k := by rw [D.ear_three F h.toInitial hi]; simp
  have h3 : D.tip F k 3 = D.d 5 := (D.ear_iff F h.member 3).mp ((D.mem_starts F).mp he)
  have hw : active (D.out F k 2).val =
      insert (D.d 2) (insert (D.d 3) (insert (D.d 5) (S.erase k))) := by
    rw [D.out_act F h.member,h.two,insert_comm (D.d 5),insert_comm (D.d 5)]
    rfl
  have hx : active (D.out F k 3).val =
      insert (D.d 4) (insert (D.d 3) (insert (D.d 5) (S.erase k))) := by
    rw [D.out_act F h.member,h3,insert_comm (D.d 5),insert_comm (D.d 5),insert_comm (D.d 3)]
    rfl
  exact F.new_label hw hx (D.injective.ne (by decide)) (D.injective.ne (by decide))
    (D.injective.ne (by decide)) (D.off_other k (by decide)) (D.off_other k (by decide))

theorem paired_plus (hi : F.Isolated) (h : D.Plus F k u) :
    (D.paired F hi h).Plus F (D.d 2) (D.d 4) := by
  refine ⟨⟨mem_insert_self _ _,D.paired_spare F hi h,D.paired_zero F hi h,D.side_label F 2⟩,
    D.tip_before F 1,?_⟩
  have hw : active (D.out F k 5).val =
      insert (D.d 2) (insert (D.d 5) (insert (D.d 0) (S.erase k))) := by
    rw [D.out_act F h.member,h.five]
    rfl
  exact F.new_label hw (D.side_active h.member 5)
    (D.injective.ne (by decide)) (fun e => D.off 2 (e.symm ▸ h.member))
    (fun e => D.off 5 (e.symm ▸ h.member)) (D.off_other k (by decide)) (D.off_inc h.member _)


end Belt
end RankCompetition.NR01.Odd.Slice
