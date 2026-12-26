module

public import RankCompetition.NR01.ShadowHexPattern

/-!
# Aligning the three transverse directions around a hexagon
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

structure Aligned (k l n u : I) : Prop where
  main : D.Plus F k u
  second : (D.rotate 2).Initial F l u
  third : (D.rotate 4).Initial F n u
  kl : k ≠ l
  kn : k ≠ n
  ln : l ≠ n

theorem shift_ear (hi : F.Isolated) {t : Fin 6} (h : (D.rotate t).Initial F k u) :
    t+3 ∈ D.starts F k := by
  have he : 3 ∈ (D.rotate t).starts F k := by rw [(D.rotate t).ear_three F h hi]; simp
  apply (D.mem_starts F).mpr
  rw [add_assoc]
  exact ((D.rotate t).mem_starts F).mp he

theorem fixed_ear (hi : F.Isolated) {t : Fin 6} (hk : k ∈ S)
    (hu : D.spare u) (ht : t+3 ∈ D.starts F k) :
    (D.rotate t).Initial F k u := by
  obtain ⟨s,hs,ht'⟩ := D.rotate_extras F hi hk hu
  have h : (D.rotate s).Initial F k u := ⟨hk,D.rotate_spare _ hu,hs,ht'⟩
  have he : s = t := add_right_cancel
    (card_le_one.mp (D.six_data F hi hk hu).1.le _ (D.shift_ear F hi h) _ ht)
  exact he ▸ h

theorem pair_ear (hi : F.Isolated) {r s : Fin 6} (hk : k ∈ S) (hl : l ∈ S)
    (ne : k ≠ l) (hr : r ∈ D.starts F k) (hs : s ∈ D.starts F l) :
    r ≠ s ∧ r+1 ≠ s ∧ s+1 ≠ r := by
  exact ⟨fun e => ne (D.separated F hi hl hk hs (e ▸ hr)),
    fun e => D.interlace F hi hk hl hr (e.symm ▸ hs),
    fun e => D.interlace F hi hl hk hs (e.symm ▸ hr)⟩

theorem align_pair (hi : F.Isolated) (h : D.Plus F k u) (hl : l ∈ S) (hn : n ∈ S)
    (hkl : k ≠ l) (hkn : k ≠ n) (hln : l ≠ n) :
    D.Aligned F k l n u ∨ D.Aligned F k n l u := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (D.six_data F hi hl h.spare).1
  obtain ⟨s,hs⟩ := card_eq_one.mp (D.six_data F hi hn h.spare).1
  have er : r ∈ D.starts F l := by rw [hr]; simp
  have es : s ∈ D.starts F n := by rw [hs]; simp
  have em : 3 ∈ D.starts F k := by rw [D.ear_three F h.toInitial hi]; simp
  have tab : ∀ i j : Fin 6, (3 ≠ i ∧ 3+1 ≠ i ∧ i+1 ≠ 3) →
      (3 ≠ j ∧ 3+1 ≠ j ∧ j+1 ≠ 3) → (i ≠ j ∧ i+1 ≠ j ∧ j+1 ≠ i) →
      i = 5 ∧ j = 1 ∨ i = 1 ∧ j = 5 := by decide
  rcases tab r s (D.pair_ear F hi h.member hl hkl em er)
    (D.pair_ear F hi h.member hn hkn em es) (D.pair_ear F hi hl hn hln er es) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨h,D.fixed_ear F hi hl h.spare er,D.fixed_ear F hi hn h.spare es,hkl,hkn,hln⟩
  exact Or.inr ⟨h,D.fixed_ear F hi hn h.spare es,D.fixed_ear F hi hl h.spare er,hkn,hkl,hln.symm⟩

theorem aligned (hi : F.Isolated) (h : D.Plus F k u) :
    ∃ l n, D.Aligned F k l n u := by
  have hc : (S.erase k).card = 2 := by
    have := card_erase_add_one h.member
    have := D.size
    omega
  obtain ⟨l,n,hln,e⟩ := card_eq_two.mp hc
  obtain ⟨hkl,hl⟩ := mem_erase.mp (show l ∈ S.erase k by rw [e]; simp)
  obtain ⟨hkn,hn⟩ := mem_erase.mp (show n ∈ S.erase k by rw [e]; simp)
  rcases D.align_pair F hi h hl hn hkl.symm hkn.symm hln with h'|h'
  · exact ⟨_,_,h'⟩
  exact ⟨_,_,h'⟩

theorem align_fixed (hi : F.Isolated) (h : D.Plus F k u) (hl : l ∈ S) (hn : n ∈ S)
    (hkl : k ≠ l) (hkn : k ≠ n) (hln : l ≠ n) (he : 1 ∈ D.starts F n) :
    D.Aligned F k l n u := by
  apply (D.align_pair F hi h hl hn hkl hkn hln).resolve_right
  intro h'
  exact hln (D.separated F hi hn hl he (D.shift_ear F hi h'.third))


end Belt
end RankCompetition.NR01.Odd.Slice
