import HalfRead

noncomputable section
open Finset StructureCompetition Module LogRank LogRank.RealMenu
namespace HalfTest

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Finite X]

theorem realCover (g : X → ι → Bool) {q j : ℕ} {r : ℝ} {T : Finset (FreeIndex ι q)}
    (ht : T.Nonempty) (hc : T.card ≤ j)
    (h : ∀ s : Finset ι, ∃ b ∈ T, ∃ z : V ι,
      (fun e => (z e).re) ∈ freeStrategy ι q b ∧ dist (bits s) z ≤ r) :
    freeMenuError g q j ≤ r := by
  refine (W_le_menuErr _ (targets_compact g) (targets_nonempty g) T ht hc).trans ?_
  rw [menuErr_le_iff _ (targets_nonempty g) T ht _ (targets_compact g)]
  intro y hy
  obtain ⟨s,rfl⟩ := bitword g y hy
  obtain ⟨b,hb,z,hz,hd⟩ := h s
  refine (Finset.inf'_le (f := fun b => strategyErr (freeStrategy ι q) b
      (fun e => (bits s e).re)) hb).trans ?_
  rw [strategyErr_eq_infDist_S]
  exact (Metric.infDist_le_dist_of_mem hz).trans ((contraction _ _).trans hd)

theorem twoUpper (g : X → ι → Bool) {i j k l : ι} (e : Apart i j k l)
    {q : ℕ} (hq : Fintype.card ι = q+1) : freeMenuError g q 2 ≤ 1/6 := by
  classical
  have ij := e.1
  have ik := e.2.1
  have il := e.2.2.1
  let v : ι → ℝ := fun t => if i = t then 1 else 0
  obtain ⟨a,ha⟩ := asStrategy (realA i j k l) v
    (by norm_num [v,realA,ij,ik,il]) hq
  obtain ⟨b,hb⟩ := asStrategy (realB i j k l) v
    (by norm_num [v,realB,ij,ik,il]) hq
  refine realCover g (insert_nonempty a {b}) (card_insert_le _ _ |>.trans (by simp)) ?_
  intro s
  rcases four i j k l s with h | h
  · refine ⟨a,by simp,_,ha _ ?_,shift i j _ _ h⟩
    rw [convertA,correctionA e,Complex.zero_re]
  · refine ⟨b,by simp,_,hb _ ?_,shift i k _ _ h⟩
    rw [convertB,correctionB e,Complex.zero_re]

theorem twoExact (g : X → ι → Bool) {i j k l : ι} (e : Apart i j k l)
    {q : ℕ} (hq : Fintype.card ι = q+1)
    (hg : ∀ s : Finset ι, ∃ x, ∀ t, g x t = true ↔ t ∈ s) :
    freeMenuError g q 2 = 1/6 :=
  le_antisymm (twoUpper g e hq) (intact g id (by omega) hg)

theorem sharp : freeMenuError
    (fun (s : Finset (Fin 4)) (i : Fin 4) => decide (i ∈ s)) 3 2 = 1/6 := by
  apply twoExact _ (show Apart (0 : Fin 4) 1 2 3 by unfold Apart; decide) (by simp)
  exact fun s => ⟨s,by simp⟩

end HalfTest
