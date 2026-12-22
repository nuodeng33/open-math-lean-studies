module

public import StructureCompetition.MatrixPolynomial.CoefficientSpace

@[expose] public section

open scoped Topology Matrix.Norms.L2Operator
open Filter

namespace StructureCompetition.MatrixPolynomial


open Polynomial

variable {D r : ℕ}

theorem max_tau_all_extrema (P : OddPosLeadPoly)
    (ht : P.tau = (P.p.natDegree + 1)/2) :
    P.numExtr = P.p.natDegree - 1 := by
  have hu : P.numExtr ≤ P.p.natDegree - 1 := P.card_extrFinset_le
  have hl : P.tau ≤ P.numExtr/2 + 1 := by
    let S := Finset.univ.filter fun j : Fin (P.numExtr + 1) => Even j.val
    have hle : P.tau ≤ S.card :=
      minCoverCount_le_of_cover P.closedRange Set.univ P.increasing_branches_cover_univ
    let f : ↥S → Fin (P.numExtr/2 + 1) := fun j => ⟨j.val.val/2,by omega⟩
    have hi : Function.Injective f := by
      intro a b h
      have he : a.val.val / 2 = b.val.val / 2 := congrArg Fin.val h
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp a.2).2
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp b.2).2
      exact Subtype.ext (Fin.ext (by omega))
    have hcard := Fintype.card_le_of_injective f hi
    rw [Fintype.card_coe,Fintype.card_fin] at hcard
    exact hle.trans hcard
  obtain ⟨k,hk⟩ := P.odd_deg
  omega

/-- Having the maximal number of local extrema accounts for the full
derivative degree. In particular the real roots are simple. -/
theorem all_extrema_simple (P : OddPosLeadPoly)
    (h : P.numExtr = P.p.natDegree - 1) :
    P.extrFinset = P.p.derivative.roots.toFinset ∧
    P.p.derivative.roots.Nodup ∧
    P.p.derivative.roots.card = P.p.natDegree - 1 := by
  have hs : P.extrFinset ⊆ P.p.derivative.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots P.deriv_ne_zero]
    exact P.deriv_eq_zero_of_isLocalExtr (P.mem_extrFinset.mp hx)
  have ha := Finset.card_le_card hs
  have hb := Multiset.toFinset_card_le P.p.derivative.roots
  have hc := (card_roots' P.p.derivative).trans (natDegree_derivative_le P.p)
  change P.extrFinset.card = _ at h
  exact ⟨Finset.eq_of_subset_of_card_le hs (by omega),
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega),by omega⟩

lemma eventually_strictMono {s : ℕ} {v : Fin s → ℝ} (hv : StrictMono v) :
    ∀ᶠ w in 𝓝 v, StrictMono w := by
  have he : ∀ᶠ w in 𝓝 v, ∀ i j : Fin s, i < j → w i < w j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · exact (((continuous_apply i).tendsto v).eventually_lt
        ((continuous_apply j).tendsto v) (hv h)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ hi => (h hi).elim
  exact he.mono fun _ hw _ _ h => hw _ _ h

/-- Joint stability of all critical points and values in arbitrary
prescribed neighborhoods. Sorting is preserved before identifying the
new extrema, and the degree bound precludes extra critical points. -/
theorem extrema_and_values_nearby (P : OddPosLeadPoly) (hd : P.p.natDegree = D)
    (he : P.numExtr = D - 1)
    {U : Set (Fin P.numExtr → ℝ)} (hu : U ∈ 𝓝 (fun j => P.extrPt j))
    {V : Set (Fin P.numExtr → ℝ)} (hv : V ∈ 𝓝 (fun j => P.p.eval (P.extrPt j))) :
    ∀ᶠ a in 𝓝 (coeffVector D P.p), ∃ Q : OddPosLeadPoly,
      Q.p = fromVector a ∧ Q.p.natDegree = D ∧
      ∃ h : P.numExtr = Q.numExtr,
        (fun j => Q.extrPt (j.cast h)) ∈ U ∧
        (fun j => Q.p.eval (Q.extrPt (j.cast h))) ∈ V ∧ Q.p.derivative.roots.Nodup := by
  let x := fun j => P.extrPt j
  let a₀ := coeffVector D P.p
  let G : CoeffVector D × (Fin P.numExtr → ℝ) → Fin P.numExtr → ℝ :=
    fun p i => (fromVector p.1).eval (p.2 i)
  have hc : Continuous G := continuous_pi fun i =>
    continuous_coeff_eval.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  have hb : G ⁻¹' V ∈ 𝓝 (a₀,x) := hc.continuousAt.preimage_mem_nhds
    (by simpa only [G, a₀, x, fromVector_left hd.le] using hv)
  obtain ⟨A,hA,B,hB,hab⟩ := mem_nhds_prod_iff.mp hb
  have hm : {w | StrictMono w} ∈ 𝓝 x := eventually_strictMono P.extrPt_strictMono
  have hbox := inter_mem hu (inter_mem hB hm)
  rw [nhds_pi, Filter.mem_pi] at hbox
  obtain ⟨I, -, W,hW,hsub⟩ := hbox
  have all : ∀ᶠ a in 𝓝 a₀, ∀ i, ∃ z ∈ W i, IsLocalExtr (fromVector a).eval z :=
    eventually_all.mpr fun i => nearby_extremum P hd (P.extrPt_mem i) (hW i)
  filter_upwards [hA,nearby_vector_odd P hd,all] with a ha hq hy
  obtain ⟨Q,hQ,hD⟩ := hq
  choose y hmem hex using hy
  obtain ⟨hyU,hyB,hyM⟩ := hsub (show y ∈ I.pi W from fun i _ => hmem i)
  have hmono : StrictMono y := hyM
  have hfs (j) : y j ∈ Q.extrFinset := by
    rw [Q.mem_extrFinset,hQ]; exact hex j
  have hcnt : P.numExtr = Q.numExtr := by
    have hle := Finset.card_le_card (show Finset.univ.image y ⊆ Q.extrFinset by
      rintro z hz
      obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hz; exact hfs j)
    rw [Finset.card_image_of_injective _ hmono.injective,Finset.card_fin] at hle
    exact le_antisymm hle (Q.card_extrFinset_le.trans_eq (hD ▸ he.symm))
  have hey : (fun j : Fin P.numExtr => Q.extrPt (j.cast hcnt)) = y := by
    let g : Fin Q.numExtr ↪o ℝ := OrderEmbedding.ofStrictMono
      (fun i => y (i.cast hcnt.symm)) (fun i j hij => hmono (by simpa using hij))
    have hg : g = Q.extrPt := Finset.orderEmbOfFin_unique' rfl
      (f := g) (fun j => hfs (j.cast hcnt.symm))
    funext i
    rw [← hg]
    exact congrArg y (Fin.ext rfl)
  refine ⟨Q,hQ,hD,hcnt,hey.symm ▸ hyU,?_,(all_extrema_simple Q (by omega)).2.1⟩
  have hval : (fun j => Q.p.eval (Q.extrPt (j.cast hcnt))) = G (a,y) := by
    funext j; rw [hQ, show Q.extrPt (j.cast hcnt) = y j from congrFun hey j]
  rw [hval]; exact hab (show (a,y) ∈ A ×ˢ B from ⟨ha,hyB⟩)

end StructureCompetition.MatrixPolynomial
