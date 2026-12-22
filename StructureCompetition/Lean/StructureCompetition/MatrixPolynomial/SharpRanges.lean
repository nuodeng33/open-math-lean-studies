module

public import StructureCompetition.MatrixPolynomial.CoefficientStability

/-!
# Private witnesses of increasing branches at the sharp degree bound

The increasing ranges alone cover the line. When the degree bound is
attained, none can be removed. A private point of the j-th such range
lies above every earlier maximum and below every subsequent minimum.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

open Set

variable {P : OddPosLeadPoly} {i j : ℕ} {z : ℝ}

/-- No other increasing range contains z. The index j counts increasing
branches starting at zero. -/
def RisePrivate (P : OddPosLeadPoly) (j : ℕ) (z : ℝ) : Prop :=
  ∀ k : Fin (P.numExtr+1), Even k.val → z ∈ (P.closedRange k).toSet → k.val = 2*j

lemma numExtr_of_sharp (h : P.tau = (P.p.natDegree+1)/2) :
    P.numExtr = 2*(P.tau-1) := by
  obtain ⟨d,hd⟩ := P.odd_deg
  have he := max_tau_all_extrema P h
  omega

theorem rise_private_exists (h : P.tau = (P.p.natDegree+1)/2) (j : Fin P.tau) :
    ∃ z, RisePrivate P j.val z := by
  have hn := numExtr_of_sharp h
  let S := Finset.univ.filter fun b : Fin (P.numExtr+1) => Even b.val
  let b : Fin (P.numExtr+1) := ⟨2*j.val,by omega⟩
  have hb : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨j.val,by simp [b,two_mul]⟩⟩
  have hc : S.card ≤ P.tau := by
    let f : ↥S → Fin P.tau := fun b => ⟨b.val.val/2,by
      have := b.val.isLt
      have := P.tau_pos
      omega⟩
    have hi : Function.Injective f := by
      intro a b he
      have h₁ : a.val.val/2 = b.val.val/2 := congrArg Fin.val he
      obtain ⟨k,hk⟩ := (Finset.mem_filter.mp a.2).2
      obtain ⟨l,hl⟩ := (Finset.mem_filter.mp b.2).2
      exact Subtype.ext (Fin.ext (by omega))
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hi
  have hbad : ¬ IsIntervalCover P.closedRange univ (S.erase b) := by
    intro hcov
    have hu : P.tau ≤ (S.erase b).card := minCoverCount_le_of_cover _ _ hcov
    exact (Finset.card_erase_lt_of_mem hb).not_ge (hc.trans hu)
  obtain ⟨z,_,hz⟩ := Set.not_subset.mp hbad
  refine ⟨z,fun k hk hzk => ?_⟩
  by_contra hne
  exact hz (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr
    ⟨fun he => hne (congrArg Fin.val he), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩,hzk⟩)

/-- It suffices to bound a point between the preceding minimum and the
next maximum. Each condition disappears at its respective infinite end. -/
lemma rise_mem (P : OddPosLeadPoly) (hi : 2*i ≤ P.numExtr)
    (hl : ∀ h : 0 < 2*i, criticalValues P ⟨2*i-1,by omega⟩ ≤ z)
    (hr : ∀ h : 2*i < P.numExtr, z ≤ criticalValues P ⟨2*i,h⟩) :
    z ∈ (P.closedRange ⟨2*i,by omega⟩).toSet := by
  rw [← branchBand_zero,branchBand]
  dsimp only
  split
  next h =>
    split
    next hp =>
      rw [sub_zero]
      simpa only [h] using hr (by omega)
    trivial
  next h =>
    split
    next hp =>
      rw [add_zero,sub_zero]
      exact ⟨.inl (hl (by omega)),.inr (hr hp)⟩
    next hp =>
      have he : 2*i = P.numExtr := by omega
      rw [add_zero]
      simpa only [he] using hl (by omega)

lemma RisePrivate.after_max {i : ℕ} (hp : RisePrivate P j z) (hij : i < j)
    (hi : 2*i+1 < P.numExtr) : criticalValues P ⟨2*i,by omega⟩ < z := by
  by_contra! h
  have hl : ∀ h : 0 < 2*i, criticalValues P ⟨2*i-1,by omega⟩ ≤ z := by
    intro hpos
    have he : 2*i-1 = 2*(i-1)+1 := by omega
    have hk : 2*(i-1)+1 < P.numExtr := by omega
    have hd := P.eval_extr_decreasing hk
    have ha := hp.after_max (i := i-1) (by omega) hk
    rw [show (⟨2*i-1,by omega⟩ : Fin P.numExtr) = ⟨2*(i-1)+1,hk⟩ from Fin.ext he]
    exact (hd.trans ha).le
  have he := hp ⟨2*i,by omega⟩ ⟨i,by simp [two_mul]⟩
    (rise_mem P (i := i) (by omega) hl (fun _ => h))
  simp only at he
  omega
termination_by i

lemma RisePrivate.before_min {i : ℕ} (hp : RisePrivate P j z) (hji : j ≤ i)
    (hi : 2*i+1 < P.numExtr) : z < criticalValues P ⟨2*i+1,hi⟩ := by
  by_contra! h
  obtain ⟨a,ha⟩ := P.even_numExtr
  have hr : ∀ h : 2*(i+1) < P.numExtr, z ≤ criticalValues P ⟨2*(i+1),h⟩ := by
    intro hk
    have hs : 2*(i+1)+1 < P.numExtr := by omega
    exact ((hp.before_min (i := i+1) (by omega) hs).trans (P.eval_extr_decreasing hs)).le
  have hl : ∀ h : 0 < 2*(i+1), criticalValues P ⟨2*(i+1)-1,by omega⟩ ≤ z := by
    intro _
    rwa [show (⟨2*(i+1)-1,by omega⟩ : Fin P.numExtr) = ⟨2*i+1,hi⟩ from Fin.ext (by simp;omega)]
  have he := hp ⟨2*(i+1),by omega⟩ ⟨i+1,by simp [two_mul]⟩
    (rise_mem P (i := i+1) (by omega) hl hr)
  simp only at he
  omega
termination_by P.numExtr-i

end StructureCompetition.MatrixPolynomial
