module

public import RankCompetition.NR01.ShadowNoFree

/-!
# A constant direction carries a triangle to an opposite triangle
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b) (F : FiveSlice W b)
  {i j k l : I}

variable (C : Wheel W b) {r : I}

def Prism (k : I) : Prop :=
  ∀ i ∈ P.L, ∀ j ∈ P.L, F.add (P.v i) k = F.add (P.v j) k

def Stable (k : I) : Prop :=
  ∀ i ∈ P.L, P.factor F i k = 1

include M F C in
theorem transverse_size : P.T.card = 3 := by
  rw [T,card_sdiff_of_subset P.subset,P.big,F.full.dim,P.triangles M F C]

theorem initial {i j : I} (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : j ≠ i) :
    j ∈ active (P.v i).val := by
  rw [P.act _ hi]
  exact mem_erase.mpr ⟨hne,P.subset hj⟩

theorem member_label (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : j ≠ i) :
    F.add (P.v i) j = i := by
  apply F.add_of_new (P.initial hi hj hne)
  · rw [P.act _ hi]
    exact notMem_erase _ _
  rw [P.same_simplex F hi (P.initial hi hj hne) hj]
  exact P.initial hj hi hne.symm

theorem opposite_label (hk : k ∈ P.T) (hp : P.Prism F k) (hi : i ∈ P.L)
    (hj : j ∈ P.L) (hne : j ≠ i) :
    F.add (F.next (P.v i) k) j = i := by
  have he : F.turn (P.v i) j k = F.add (P.v i) k := by
    rw [FiveSlice.turn,P.same_simplex F hi (P.initial hi hj hne) hj]
    exact hp j hj i hi
  have hjk : j ≠ k := fun e => (mem_sdiff.mp hk).2 (e ▸ hj)
  exact (F.turn_at_square (P.initial hi hj hne) (P.trans_active hi hk) hjk he).2.trans
    (P.member_label F hi hj hne)

include M C in
theorem opposite (hk : k ∈ P.T) (hp : P.Prism F k) :
    ∃ Q : Packet W b, ∃ t ∈ Q.T, Q.L = P.L ∧ Q.Prism F t ∧
      (∀ i ∈ P.L, Q.v i = F.next (P.v i) k) ∧
      (∀ i ∈ P.L, F.next (Q.v i) t = P.v i) := by
  obtain ⟨a,d,g,had,hag,hdg,e⟩ := card_eq_three.mp (P.triangles M F C)
  have ha : a ∈ P.L := by rw [e]; simp
  have hd : d ∈ P.L := by rw [e]; simp
  have hg : g ∈ P.L := by rw [e]; simp
  have hkeep (r : I) (hr : r ∈ P.L) (hne : r ≠ a) :
      r ∈ active (F.next (P.v a) k).val :=
    F.keeps (P.trans_active ha hk) (P.initial ha hr hne) (fun e => (mem_sdiff.mp hk).2 (e ▸ hr))
  have hfd := P.opposite_label F hk hp ha hd had.symm
  have hfg := P.opposite_label F hk hp ha hg hag.symm
  have hfork : F.Fork (F.next (P.v a) k) d g :=
    ⟨hkeep _ hd had.symm,hkeep _ hg hag.symm,hdg,hfd.trans hfg.symm⟩
  obtain ⟨Q,hL,hU,h0,h1,h2⟩ := F.rooted M C hfork
  rw [hfd,← e] at hL
  rw [hfd] at h0 hU
  have he (r : I) (hr : r ∈ P.L) (hne : r ≠ a) :
      F.next (F.next (P.v a) k) r = F.next (P.v r) k := by
    have hn : r ≠ k := fun e => (mem_sdiff.mp hk).2 (e ▸ hr)
    have ht : F.turn (P.v a) r k = F.add (P.v a) k := by
      rw [FiveSlice.turn,P.same_simplex F ha (P.initial ha hr hne) hr]
      exact hp r hr a ha
    rw [← (F.turn_at_square (P.initial ha hr hne) (P.trans_active ha hk) hn ht).1,
      P.same_simplex F ha (P.initial ha hr hne) hr]
  have hw (r : I) (hr : r ∈ P.L) : Q.v r = F.next (P.v r) k := by
    rw [e,mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact h0
    · exact h1.trans (he _ hd had.symm)
    exact h2.trans (he _ hg hag.symm)
  let t := F.add (P.v a) k
  have ht : t ∈ Q.T := by
    rw [T,hL,hU]
    exact mem_sdiff.mpr ⟨mem_insert_of_mem ((F.star _).adds _ (P.trans_active ha hk)),
      fun h => P.untouched F ha hk (P.subset h)⟩
  have he' (r : I) (hr : r ∈ P.L) : F.add (Q.v r) t = k ∧ F.next (Q.v r) t = P.v r := by
    unfold t
    rw [hw _ hr,hp a ha r hr,F.back_add (P.trans_active hr hk),F.back (P.trans_active hr hk)]
    exact ⟨rfl,rfl⟩
  refine ⟨Q,t,ht,hL,?_,hw,fun r hr => (he' r hr).2⟩
  intro r hr s hs
  rw [hL] at hr hs
  exact (he' r hr).1.trans (he' s hs).1.symm


end Packet

end RankCompetition.NR01.Odd.Slice
