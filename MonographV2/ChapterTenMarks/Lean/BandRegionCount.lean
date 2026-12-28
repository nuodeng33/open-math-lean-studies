import BandProjection
import GapCircleCut
namespace Chapter10.WeakJacobian.Paper.Pert.Bands
open Set Filter Topology Finset
noncomputable section
open Classical
set_option linter.style.haveILetI false
attribute [local irreducible] orderedHeight

abbrev C := ↥(circleSet 1)

theorem circle_components_one : Nat.card (ConnectedComponents C)=1 := by
  haveI : Nonempty C := ⟨⟨(1,0),by change (1:ℝ)^2+0^2=1^2;norm_num⟩⟩
  haveI : PreconnectedSpace C := phys_circle_preconnected
  have e := ConnectedComponents.equivOfIsClopenOfIsConnected
    (U:=fun _ : Unit => (Set.univ : Set C)) (fun _=>isClopen_univ)
    (fun i j h=>(h (Subsingleton.elim i j)).elim)
    (by ext x;simp) (fun _=>⟨Set.univ_nonempty,isPreconnected_univ⟩)
  rw [Nat.card_congr e]
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem gapDomain_eq_holes (f:Fin 35→C→ℝ) (j:Fin 34) :
    gapDomain f j = (gapHoles f j)ᶜ := by
  ext z
  have h : orderedHeight f (lowerIndex j) z ≤ orderedHeight f (upperIndex j) z :=
    orderedHeight_mono f z (by change j.val≤j.val+1;omega)
  change orderedHeight f (lowerIndex j) z < orderedHeight f (upperIndex j) z ↔
    ¬ orderedHeight f (lowerIndex j) z=orderedHeight f (upperIndex j) z
  exact ⟨ne_of_lt,lt_of_le_of_ne h⟩

theorem gap_component_count (f : Fin 35→C→ℝ) (j : Fin 34)
    (hfin : (gapHoles f j).Finite) (hn : (gapHoles f j).Nonempty) :
    Nat.card (ConnectedComponents (gapDomain f j))=(gapHoles f j).ncard := by
  exact gap_circle_cc f j hfin hn

theorem band_count_caps (f : Fin 35→C→ℝ) (hf:∀ i,Continuous (f i)) (b:Bool) :
    Nat.card (ConnectedComponents (relativeBand f (.inl b)))=1 := by
  rw [Nat.card_congr (bandBaseEquiv f hf (.inl b))]
  exact circle_components_one
theorem band_count_mid (f : Fin 35→C→ℝ) (hf:∀ i,Continuous (f i)) (j:Fin 34)
    (hfin : (gapHoles f j).Finite) (hn : (gapHoles f j).Nonempty) :
    Nat.card (ConnectedComponents (relativeBand f (.inr j)))=(gapHoles f j).ncard := by
  rw [Nat.card_congr (bandBaseEquiv f hf (.inr j))]
  exact gap_component_count f j hfin hn

theorem cylinder_count (f : Fin 35→C→ℝ) (hf:∀ i,Continuous (f i))
    (hfin : ∀ j,(gapHoles f j).Finite ∧ (gapHoles f j).Nonempty) :
    Nat.card (ConnectedComponents (complement f))=2+∑ j:Fin 34,(gapHoles f j).ncard := by
  haveI (k : BandIndex) : Finite (ConnectedComponents (relativeBand f k)) := by
    apply Nat.finite_of_card_ne_zero
    cases k with
    | inl b => rw [band_count_caps f hf b];decide
    | inr j => rw [band_count_mid f hf j (hfin j).1 (hfin j).2]
               have hs : (hfin j).1.toFinset.Nonempty := by
                 obtain ⟨x,hx⟩ := (hfin j).2
                 exact ⟨x,(hfin j).1.mem_toFinset.mpr hx⟩
               rw [Set.ncard_eq_toFinset_card _ (hfin j).1]
               exact Nat.ne_of_gt (card_pos.mpr hs)
  rw [Nat.card_congr (band_components_equiv f hf),Nat.card_sigma,Fintype.sum_sum_type]
  simp only [band_count_caps f hf,band_count_mid f hf _ (hfin _).1 (hfin _).2,Finset.sum_const,
    Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,mul_one]
  norm_num

#print axioms cylinder_count
end
end Chapter10.WeakJacobian.Paper.Pert.Bands
