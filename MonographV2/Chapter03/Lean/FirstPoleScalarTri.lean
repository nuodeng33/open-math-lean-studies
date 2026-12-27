import FirstPoleReadout

/-! The ninth and seventh rows fix the slope trace and P₅. For
the remaining three low rows, each normalized displacement can
replace its pivot successively in a common field of definition. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000
variable {K : Type} [Field K] {A : ValuationSubring K}
  [CharZero (ResidueField A)] {τ : K} {D : IntermediateField ℚ (ResidueField A)}

theorem tracked_lower {T B W L P : K[X]} (hτ : τ≠0) (hs : A.valuation τ<1)
    (hT : T=L+B*W) (z0 : T.coeff 0=0) (z4 : T.coeff 4=0)
    (hl : L.natDegree≤6) (hg : (parityGrade A.valuation (A.valuation τ)).Good L)
    (hb : tracked A τ D B) (hw : tracked A τ D W) (hp : known A τ D 11 (P.coeff 11))
    (he : ∀ i, i=1 ∨ i=2 → view A τ L i ∈ D)
    (h3 : A.valuation (L.coeff 3-P.coeff 11)<A.valuation τ)
    (h5 : A.valuation (L.coeff 5)<A.valuation τ) (h6 : A.valuation (L.coeff 6)<1) :
    tracked A τ D L := by
  have determined (j : ℕ) (h : T.coeff j=0) : view A τ L j ∈ D := by
    have hw' := tracked.mul hτ hs hb hw
    rw [hT,coeff_add] at h
    have eq := layer_add hτ (hg j) (hw'.1 j)
    rw [h,layer_zero] at eq
    rw [view,eq_neg_of_add_eq_zero_left eq.symm]
    exact D.neg_mem (hw'.2 _)
  apply tracked_degree hl hg
  intro i hi
  rcases (show (i=1 ∨ i=2) ∨ i=0 ∨ i=4 ∨ i=3 ∨ i=5 ∨ i=6 by omega) with h|rfl|rfl|rfl|rfl|rfl
  · exact he _ h
  · exact determined _ z0
  · exact determined _ z4
  · have hpp : (parityGrade A.valuation (A.valuation τ)).pure 3 (P.coeff 11) :=
      (parityGrade A.valuation (A.valuation τ)).period (by decide) hp.1
    have h := (layer_sub hτ (hg 3) hpp).symm.trans (view_vanish hτ h3 (by decide))
    rw [view,sub_eq_zero.mp h]
    exact hp.2
  · rw [view,view_vanish hτ h5 (by decide)]
    exact D.zero_mem
  rw [view,layer_even _ _ (by decide),(red_vanish h6.le).mpr h6]
  exact D.zero_mem


def scaledSlot (A : ValuationSubring K) (τ s : K) (L P : K[X]) (i : ℕ) :=
  layer A τ i (s*(L.coeff i - if i=3 then P.coeff 11 else 0))

theorem triangular_rows (hτ : τ≠0) (hs : A.valuation τ<1)
    {T V W L P : K[X]} {t d r h s : K} (ell : ResidueField A)
    (hV : Centered V 8) (hL : L.natDegree≤6)
    (v0 : tracked A τ D V)
    (base : tracked A τ D (basePart T V W L P t d r h))
    (hh : known A τ D 0 h)
    (pg : (parityGrade A.valuation (A.valuation τ)).Good P)
    (hp6 : view A τ P 6 ∈ D) (hp7 : view A τ P 7 ∈ D)
    (hp8 : view A τ P 8 ∈ D) (hp9 : view A τ P 9 ∈ D)
    (rows : ∀ i, 4 < i ∨ i=3 →
      layer A τ i (cut V i (linearPart T V W L P t d r h)) =
        scaledSlot A τ s L P i + if i%2=1 then ell * view A τ V (i-1) else 0) :
    ell ∈ D ∧ view A τ P 5 ∈ D ∧
    (scaledSlot A τ s L P 6 ∈ D ↔ view A τ P 4 ∈ D) ∧
    (scaledSlot A τ s L P 5 ∈ D ↔ view A τ P 3 ∈ D) ∧
    (view A τ P 3 ∈ D → (scaledSlot A τ s L P 3 ∈ D ↔ view A τ P 1 ∈ D)) := by
  have pivot := linear_pivot hτ hs v0 base hh pg hp6 hp8
  have top (j : ℕ) (hj : 6 < j) : scaledSlot A τ s L P j = 0 := by
    rw [scaledSlot,ite_eq_right (by omega : j≠3),coeff_eq_zero_above hL hj,
      sub_zero,mul_zero,layer_zero]
  have h9 := (pivot 9 (by decide) hp9).mpr hp7
  have vv : view A τ V 8=1 := by rw [view,hV.top,layer_even _ _ (by decide),red_one]
  rw [rows 9 (by decide),top 9 (by decide),zero_add,
    ite_eq_left (by decide : (9:ℕ)%2=1)] at h9
  change ell * view A τ V 8 ∈ D at h9
  rw [vv,mul_one] at h9
  have h7 : view A τ P 5∈D := by
    apply (pivot 7 (by decide) hp7).mp
    rw [rows 7 (by decide),top 7 (by decide),zero_add,ite_eq_left (by decide)]
    exact D.mul_mem h9 (v0.2 _)
  have step (i : ℕ) (hi : 4 < i ∨ i=3) (hpi : view A τ P i∈D) :
      scaledSlot A τ s L P i∈D ↔ view A τ P (i-2)∈D := by
    have a := pivot i (by omega) hpi
    rw [rows i hi] at a
    have b : (if i%2=1 then ell*view A τ V (i-1) else 0) ∈ D := by
      split
      · exact D.mul_mem h9 (v0.2 _)
      exact D.zero_mem
    rw [←a]
    constructor
    · intro h
      exact D.add_mem h b
    intro h
    have r' := D.sub_mem h b
    rwa [add_sub_cancel_right] at r'
  exact ⟨h9,h7,step 6 (by decide) hp6,step 5 (by decide) h7,step 3 (by decide)⟩

#print axioms tracked_lower
#print axioms triangular_rows
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
