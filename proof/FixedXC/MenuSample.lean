module

public import FixedXC.MenuThreshold

/-! Finite witnesses of minimum size for the linear dimension obstruction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Dictionary StructureCompetition Set

namespace Library

variable {n m w j : ℕ} {K : Set (Fin n → ℝ)}

open scoped Classical in
def Sparse (T : Finset (Fin n → ℝ)) (w : ℕ) : Prop :=
  ∀ V : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ V ≤ w →
    (T.filter (fun x => x ∈ V)).card ≤ Module.finrank ℝ V

theorem sample (hc : Convex ℝ K) (hn : K.Nonempty) (hw : 1 ≤ w)
    (hr : w < Set.finrank ℝ K) (m : ℕ) :
    ∃ T : Finset (Fin n → ℝ), T.card = m ∧ (T : Set (Fin n → ℝ)) ⊆ K ∧ Sparse T w := by
  classical
  induction m with
  | zero => exact ⟨∅,rfl,by simp,fun V _ => by simp⟩
  | succ m ih =>
    obtain ⟨T,ht,hK,hT⟩ := ih
    let P (S : Finset (Fin n → ℝ)) := Submodule.span ℝ (S : Set (Fin n → ℝ))
    let I := T.powerset.filter (fun S => Module.finrank ℝ (P S) ≤ w)
    have hbad (S : ↥I) : ¬ K ⊆ P S.val := fun he =>
      hr.not_ge ((Submodule.finrank_mono (Submodule.span_le.mpr he)).trans
        (Finset.mem_filter.mp S.property).2)
    obtain ⟨x,hx,he⟩ := avoid (fun S : ↥I => P S.val) hc hn hbad Finset.univ
    have outside (S : Finset (Fin n → ℝ)) (hs : S ⊆ T)
        (hs' : Module.finrank ℝ (P S) ≤ w) : x ∉ P S :=
      he ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hs'⟩⟩ (Finset.mem_univ _)
    have hnew : x ∉ T := by
      intro h
      apply outside {x} (Finset.singleton_subset_iff.mpr h)
      · exact (finrank_span_le_card (R := ℝ) (↑({x} : Finset _) : Set (Fin n → ℝ))).trans
          (by simpa using hw)
      · exact Submodule.subset_span (by simp)
    refine ⟨insert x T,by rw [Finset.card_insert_of_notMem hnew,ht],?_,?_⟩
    · simpa using (Set.insert_subset hx hK)
    intro V hV
    rw [Finset.filter_insert]
    split_ifs with h
    · let S := T.filter (fun y => y ∈ V)
      have hsub : P S ≤ V := Submodule.span_le.mpr (fun _ hy => (Finset.mem_filter.mp hy).2)
      have hdim := (Submodule.finrank_mono hsub).trans hV
      have hlt : P S < V := lt_of_le_of_ne hsub fun eq =>
        outside S (Finset.filter_subset _ _) hdim (eq.symm ▸ h)
      have hsmall : S.card ≤ Module.finrank ℝ (P S) := by
        refine le_trans (Finset.card_le_card ?_) (hT (P S) hdim)
        exact fun _ hy => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hy).1,Submodule.subset_span hy⟩
      exact (Finset.card_insert_le x S).trans ((Nat.succ_le_succ hsmall).trans
        (Submodule.finrank_lt_finrank_of_lt hlt))
    · exact hT V hV

theorem Sparse.capacity {T : Finset (Fin n → ℝ)} (hs : Sparse T w)
    (hj : 1 ≤ j) (he : error (T : Set (Fin n → ℝ)) w j = 0) : T.card ≤ j*w := by
  classical
  obtain ⟨D,hD⟩ := attain T.finite_toSet.isCompact w hj
  rw [he] at hD
  let B (i : Fin j) := T.filter (fun x => x ∈ space (D i))
  have hcov : T ⊆ Finset.univ.biUnion B := by
    intro x hx
    obtain ⟨i,a,ha⟩ := hD x hx
    rw [dist_le_zero] at ha
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hx,ha.symm ▸ mem_space (D i) a⟩⟩
  have hcard (i) : (B i).card ≤ w :=
    (hs _ (space_rank (D i))).trans (space_rank _)
  refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcard i)

end Library

end FixedXC
