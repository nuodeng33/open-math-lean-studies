module

public import RankCompetition.NR01.ShadowTetra

/-!
# Rooting a triangle at any one of its vertices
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

variable {n : ℕ} (M : Picture n W b) (C : Wheel W b) {k l : I}

structure Fork (x : Points W b) (i j : I) : Prop where
  left : i ∈ active x.val
  right : j ∈ active x.val
  diff : i ≠ j
  common : F.add x i = F.add x j

theorem Fork.swap {G : FiveSlice W b} (h : G.Fork x i j) : G.Fork x j i :=
  ⟨h.right,h.left,h.diff.symm,h.common.symm⟩

theorem Fork.next {G : FiveSlice W b} (h : G.Fork x i j) :
    G.next (G.next x i) j = G.next x j := by
  apply G.unique (G.keeps h.left h.right h.diff.symm) (G.omits h.right)
  intro t ht ne
  rw [G.exchange h.left] at ht
  rcases mem_insert.mp ht with rfl|ht'
  · rw [h.common]
    exact (G.star _).adds _ h.right
  exact G.keeps h.right (mem_erase.mp ht').2 ne

include M C in
theorem rooted (h : F.Fork x i j) :
    ∃ P : Packet W b, P.L = {F.add x i,i,j} ∧ P.U = insert (F.add x i) (active x.val) ∧
      P.v (F.add x i) = x ∧ P.v i = F.next x i ∧ P.v j = F.next x j := by
  let a := F.add x i
  let U := insert a (active x.val)
  let V : Finset (Points W b) := {x,F.next x i,F.next x j}
  have ha : a ∉ active x.val := F.enters h.left
  have hv : V.card = 3 := card_eq_three.mpr
    ⟨_,_,_,(F.linked h.left).ne,(F.linked h.right).ne,
      fun e => h.diff (F.next_inj x h.left h.right e),rfl⟩
  have hu : U.card = 6 := by unfold U; rw [card_insert_of_notMem ha,F.full.card]
  have hsub (v : Points W b) (hV : v ∈ V) : active v.val ⊆ U := by
    simp only [V,mem_insert,mem_singleton] at hV
    unfold U a
    rcases hV with rfl|rfl|rfl
    · exact subset_insert _ _
    · rw [F.exchange h.left]
      exact insert_subset_insert _ (erase_subset _ _)
    rw [F.exchange h.right,h.common]
    exact insert_subset_insert _ (erase_subset _ _)
  obtain ⟨P,hp,_⟩ := F.six hu (by omega : 3 ≤ V.card) hsub
  have hpt (d : I) (hd : d ∈ U) (v : Points W b) (he : active v.val = U.erase d) :
      d ∈ P.L ∧ P.v d = v := by
    have hd' : d ∈ P.L := by
      by_contra hn
      exact P.full d (mem_sdiff.mpr ⟨hp.symm ▸ hd,hn⟩) v (by rw [hp,he])
    refine ⟨hd',active_injective W b ?_⟩
    change active (P.v d).val = active v.val
    rw [P.act d hd',hp,he]
  have hae : a ≠ i := fun e => ha (e.symm ▸ h.left)
  have haj : a ≠ j := fun e => ha (e.symm ▸ h.right)
  have h0 := hpt a (mem_insert_self _ _) x (by unfold U; rw [erase_insert ha])
  have h1 := hpt i (mem_insert_of_mem h.left) (F.next x i) (by
    rw [F.exchange h.left]
    unfold U
    rw [erase_insert_of_ne hae])
  have h2 := hpt j (mem_insert_of_mem h.right) (F.next x j) (by
    rw [F.exchange h.right,← h.common]
    unfold U
    rw [erase_insert_of_ne haj])
  refine ⟨P,?_,hp,h0.2,h1.2,h2.2⟩
  symm
  apply eq_of_subset_of_card_le
    (insert_subset h0.1 (insert_subset h1.1 (singleton_subset_iff.mpr h2.1)))
  rw [P.triangles M F C,
    show ({a,i,j} : Finset I).card = 3 from card_eq_three.mpr ⟨a,i,j,hae,haj,h.diff,rfl⟩]

include M C in
theorem third_entry (h : F.Fork x i j) (hk : k ∈ active x.val) (hki : k ≠ i)
    (hkj : k ≠ j) : F.add x k ≠ F.add x i := by
  obtain ⟨P,hL,hU,_⟩ := F.rooted M C h
  have hka : k ≠ F.add x i := fun e => F.enters h.left (e ▸ hk)
  have hkt : k ∈ P.T := by
    rw [Packet.T,hU,hL]
    exact mem_sdiff.mpr ⟨mem_insert_of_mem hk,by simp [hka,hki,hkj]⟩
  intro e
  apply P.full k hkt (F.next x k)
  rw [hU,F.exchange hk,e,erase_insert_of_ne hka.symm]

theorem corner_support (hi : i ∈ active x.val) (hj : j ∈ active x.val) (hne : i ≠ j) :
    ∃ S : Finset I, S.card = 3 ∧ S ⊆ active x.val ∧ S ⊆ active (F.next x i).val ∧
      S ⊆ active (F.next x j).val ∧ S ⊆ active (F.next (F.next x i) j).val ∧
      S ⊆ active (F.next (F.next x j) i).val := by
  let S := ((active x.val).erase i).erase j
  have hsz : S.card = 3 := by
    have := card_erase_add_one hi
    have := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hj⟩ : j ∈ (active x.val).erase i)
    have := F.full.card x
    unfold S
    omega
  have hs (r : I) (hr : r ∈ S) : r ∈ active x.val ∧ r ≠ i ∧ r ≠ j := by
    obtain ⟨h1,h2⟩ := mem_erase.mp hr
    exact ⟨(mem_erase.mp h2).2,(mem_erase.mp h2).1,h1⟩
  have h1 : S ⊆ active (F.next x i).val := fun _ h => F.keeps hi (hs _ h).1 (hs _ h).2.1
  have h2 : S ⊆ active (F.next x j).val := fun _ h => F.keeps hj (hs _ h).1 (hs _ h).2.2
  exact ⟨S,hsz,fun _ h => (hs _ h).1,h1,h2,
    fun _ h => F.keeps (F.keeps hi hj hne.symm) (h1 h) (hs _ h).2.2,
    fun _ h => F.keeps (F.keeps hj hi hne) (h2 h) (hs _ h).2.1⟩

theorem corner_order (hi : i ∈ active x.val) (hj : j ∈ active x.val)
    (hn : F.add x i ≠ F.add x j)
    (h0 : C.num x = 0) (h1 : C.num (F.next x i) = 1) (h2 : 1 < C.num (F.next x j)) :
    C.num (F.next (F.next x i) j) ≤ C.num (F.next (F.next x j) i) := by
  have hne : i ≠ j := fun e => hn (congrArg (F.add x) e)
  let v := F.next (F.next x i) j
  let w := F.next (F.next x j) i
  obtain ⟨S,hs,hx,hxi,hxj,hv,hw⟩ := F.corner_support hi hj hne
  have h3 := C.face_order F hs hx hxj (F.linked hj) hxi hv
    (by unfold Wheel.num at *; omega) (by unfold Wheel.num at *; omega)
  have hvj : v ≠ F.next x j := by
    intro e
    have hnew : F.add x i ∈ active v.val :=
      F.keeps (F.keeps hi hj hne.symm) ((F.star x).adds _ hi)
        (fun eh => F.enters hi (eh.symm ▸ hj))
    rw [e] at hnew
    exact F.off_next hj (F.enters hi) hn hnew
  have hvi : C.num v < C.num (F.next x j) :=
    lt_of_le_of_ne h3.2 (C.num_inj.ne hvj)
  have hwx : w ≠ x := by
    intro e
    have h' : i ∉ active w.val := F.omits (F.keeps hj hi hne)
    exact h' (e.symm ▸ hi)
  have hwi : w ≠ F.next x i := by
    intro e
    have hnew : F.add x j ∈ active w.val :=
      F.keeps (F.keeps hj hi hne) ((F.star x).adds _ hj)
        (fun eh => F.enters hj (eh.symm ▸ hi))
    rw [e] at hnew
    exact F.off_next hi (F.enters hj) hn.symm hnew
  change C.num v ≤ C.num w
  by_contra! h
  have hlt : C.num (F.next x i) < C.num w := by
    have := C.num_inj.ne hwi
    have := C.num_inj.ne hwx
    omega
  have hp := C.face_order F hs hxi hv (F.linked (F.keeps hi hj hne.symm)) hw hxj hlt h
  exact hvi.not_ge hp.2

end FiveSlice

end RankCompetition.NR01.Odd.Slice
