import FirstPoleAlgebra

/-! A subfield test for a low pole. Two free rows survive, while the
slots in degrees 0 and 4 of L are fixed by the canonical section. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1950000
set_option maxRecDepth 21000

variable {K : Type} [Field K] {V : ValuationSubring K}
  [CharZero (ResidueField V)] {τ : K} {D : IntermediateField ℚ (ResidueField V)}

def view (V : ValuationSubring K) (τ : K) (P : K[X]) (i : ℕ) :=
  layer V τ i (P.coeff i)

theorem tracked_degree {P : K[X]} {n : ℕ} (hp : P.natDegree≤n)
    (hg : (parityGrade V.valuation (V.valuation τ)).Good P)
    (he : ∀ i, i≤n → view V τ P i ∈ D) : tracked V τ D P := by
  refine ⟨hg, fun j => ?_⟩
  by_cases hj : j≤n
  · exact he j hj
  rw [coeff_eq_zero_above hp (by omega : n < j),layer_zero]
  exact D.zero_mem

theorem tracked_centered {P : K[X]} {n : ℕ} (hp : Centered P (n+2)) (hn : n%2=0)
    (hg : (parityGrade V.valuation (V.valuation τ)).Good P)
    (he : ∀ i, i≤n → view V τ P i ∈ D) : tracked V τ D P := by
  apply tracked_degree hp.degree.le hg
  intro i hi
  rcases (show i≤n ∨ i=n+1 ∨ i=n+2 by omega) with h|rfl|rfl
  · exact he _ h
  · have h : P.coeff (n+1)=0 := hp.prev (by omega)
    rw [view,h,layer_zero]
    exact D.zero_mem
  rw [view,hp.top,layer_even _ _ (by omega),red_one]
  exact D.one_mem

omit [CharZero (ResidueField V)] in
theorem view_vanish {x : K} {i : ℕ} (hu : τ≠0) (hx : V.valuation x<V.valuation τ)
    (hi : i%2=1) : layer V τ i x=0 := by
  have h : V.valuation (x/τ)<1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (pos_of_ne_zero (V.valuation.ne_zero_iff.mpr hu))).mpr hx
  rw [layer_odd _ _ hi]
  exact (red_vanish h.le).mpr h

theorem tracked_p {P B : K[X]} (hτ : τ≠0) (hs : V.valuation τ<1)
    (p : P.natDegree≤11) (hg : (parityGrade V.valuation (V.valuation τ)).Good P)
    (hb : tracked V τ D B) (h10 : P.coeff 10=0)
    (h9 : P.coeff 9=B.coeff 6*P.coeff 11)
    (he : ∀ i, i≤8 ∨ i=11 → view V τ P i ∈ D) :
    tracked V τ D P := by
  apply tracked_degree p hg
  intro i hi
  rcases (show (i≤8 ∨ i=11) ∨ i=10 ∨ i=9 by omega) with h|rfl|rfl
  · exact he _ h
  · rw [view,h10,layer_zero]
    exact D.zero_mem
  have hx : layer V τ 9 (P.coeff 9)=
      layer V τ (6+11) (B.coeff 6*P.coeff 11) := by rw [h9];rfl
  rw [view,hx,layer_mul hτ hs (hb.1 6) (hg 11),ite_eq_right (by decide)]
  exact D.mul_mem (hb.2 6) (he 11 (by decide))

theorem tracked_L {T B W L P : K[X]} (hτ : τ≠0) (hs : V.valuation τ<1)
    (hT : T=L+B*W) (z0 : T.coeff 0=0) (z4 : T.coeff 4=0)
    (hl : L.natDegree≤6) (hg : (parityGrade V.valuation (V.valuation τ)).Good L)
    (hb : tracked V τ D B) (hw : tracked V τ D W) (hp : tracked V τ D P)
    (he : ∀ i, i=1 ∨ i=2 → view V τ L i ∈ D)
    (h3 : V.valuation (L.coeff 3-P.coeff 11)<V.valuation τ)
    (h5 : V.valuation (L.coeff 5)<V.valuation τ) (h6 : V.valuation (L.coeff 6)<1) :
    tracked V τ D L := by
  have determined (j : ℕ) (h : T.coeff j=0) : view V τ L j ∈ D := by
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
  · have hpp : (parityGrade V.valuation (V.valuation τ)).pure 3 (P.coeff 11) :=
      (parityGrade V.valuation (V.valuation τ)).period (by decide) (hp.1 11)
    have h := (layer_sub hτ (hg 3) hpp).symm.trans (view_vanish hτ h3 (by decide))
    rw [view,sub_eq_zero.mp h]
    exact hp.2 11
  · rw [view,view_vanish hτ h5 (by decide)]
    exact D.zero_mem
  rw [view,layer_even _ _ (by decide),(red_vanish h6.le).mpr h6]
  exact D.zero_mem

#print axioms tracked_centered
#print axioms view_vanish
#print axioms tracked_p
#print axioms tracked_L
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
