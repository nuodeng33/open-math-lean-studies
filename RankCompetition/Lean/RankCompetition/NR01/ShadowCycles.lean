module

public import RankCompetition.NR01.ShadowBelt

/-!
# Certifying small cycles inside a face
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace FiveSlice

variable (F : FiveSlice W b) {x y : Points W b} {i j : I}

variable {S : Finset I} {k l : I}

include F in
theorem third_vertex {u v w : Points W b} (hs : S.card = 4)
    (hu : S ⊆ active u.val) (hv : S ⊆ active v.val) (hw : S ⊆ active w.val)
    (hne : u ≠ v) : w = u ∨ w = v := by
  obtain ⟨z,_,_,hall⟩ := F.edge_of_four hs hu
  exact (hall _ hw).imp_right fun e => e.trans ((hall _ hv).resolve_left hne.symm).symm

theorem swap_vertex (hx : active x.val = insert i (insert j S))
    (hy : active y.val = insert k (insert j S))
    (hij : i ≠ j) (hik : i ≠ k) (hi : i ∉ S) :
    F.next x i = y := by
  have hix : i ∈ active x.val := by rw [hx]; exact mem_insert_self _ _
  apply F.unique hix
  · rw [hy]
    simp [hij,hik,hi]
  intro t ht hn
  rw [hx] at ht
  rw [hy]
  exact mem_insert_of_mem ((mem_insert.mp ht).resolve_left hn)

theorem new_label (hx : active x.val = insert i (insert j S))
    (hy : active y.val = insert k (insert j S))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : i ∉ S) (hk : k ∉ S) :
    F.add x i = k := by
  have hix : i ∈ active x.val := by rw [hx]; exact mem_insert_self _ _
  apply F.add_of_new hix
  · rw [hx]
    simp [hik.symm,hjk.symm,hk]
  rw [F.swap_vertex hx hy hij hik hi,hy]
  exact mem_insert_self _ _

include F in
theorem triangle_cover (hs : S.card = 3)
    {u v w z : Points W b} (hu : active u.val = insert i (insert j S))
    (hv : active v.val = insert j (insert k S)) (hw : active w.val = insert k (insert i S))
    (hi : i ∉ S) (hj : j ∉ S) (hk : k ∉ S) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hz : S ⊆ active z.val) : z = u ∨ z = v ∨ z = w := by
  let e : Belt W b S 3 := {
    d := ![i,j,k]
    pt := ![u,v,w]
    lo := le_rfl
    hi := by decide
    size := hs
    injective := by
      intro a b' he
      fin_cases a <;> fin_cases b'
      · rfl
      · exact (hij he).elim
      · exact (hik he).elim
      · exact (hij he.symm).elim
      · rfl
      · exact (hjk he).elim
      · exact (hik he.symm).elim
      · exact (hjk he.symm).elim
      · rfl
    off := by intro a; fin_cases a; exact hi; exact hj; exact hk
    act := by intro a; fin_cases a; exact hu; exact hv; exact hw
  }
  obtain ⟨a,rfl⟩ := e.covers F hz
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

include F in
theorem square_cover (hs : S.card = 3)
    {u v w t z : Points W b} (hu : active u.val = insert i (insert j S))
    (hv : active v.val = insert j (insert k S)) (hw : active w.val = insert k (insert l S))
    (ht : active t.val = insert l (insert i S))
    (hi : i ∉ S) (hj : j ∉ S) (hk : k ∉ S) (hl : l ∉ S)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hz : S ⊆ active z.val) : z = u ∨ z = v ∨ z = w ∨ z = t := by
  let e : Belt W b S 4 := {
    d := ![i,j,k,l]
    pt := ![u,v,w,t]
    lo := by decide
    hi := by decide
    size := hs
    injective := by
      intro a b' he
      fin_cases a <;> fin_cases b'
      · rfl
      · exact (hij he).elim
      · exact (hik he).elim
      · exact (hil he).elim
      · exact (hij he.symm).elim
      · rfl
      · exact (hjk he).elim
      · exact (hjl he).elim
      · exact (hik he.symm).elim
      · exact (hjk he.symm).elim
      · rfl
      · exact (hkl he).elim
      · exact (hil he.symm).elim
      · exact (hjl he.symm).elim
      · exact (hkl he.symm).elim
      · rfl
    off := by intro a; fin_cases a; exact hi; exact hj; exact hk; exact hl
    act := by intro a; fin_cases a; exact hu; exact hv; exact hw; exact ht
  }
  obtain ⟨a,rfl⟩ := e.covers F hz
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

end FiveSlice

end RankCompetition.NR01.Odd.Slice
