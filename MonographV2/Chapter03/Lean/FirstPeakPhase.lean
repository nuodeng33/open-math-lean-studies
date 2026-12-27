import FirstPeakWeights
import FirstPeakPlace
import FirstPeakDescent

/-! Choose a unit change of the high scale so that every surviving
coordinate comes from the original prime. The zero test is unchanged.
This avoids using the residue degree of an arbitrary root extension. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare IsLocalRing Tail
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K}

def reduced (A : ValuationSubring K) (w : RowInput K) :=
  FreeRows.input (red A ∘ FreeRows.vec w)

omit [CharZero K] in
theorem capture_slot (hs : supports A.valuation q σ)
    {ρ δ : K} (he : Descends A.valuation (firstMap σ) ρ δ)
    (w : RowInput K) (hw : Compact A.valuation w)
    (i : Fin 11) (eq : FreeRows.vec w i=ρ^(degree i)*firstMap σ (coordinate i)) :
    ∃ a, restrictResidue hs a=FreeRows.vec (dilate (red A δ) (reduced A w)) i := by
  rw [weight,reduced,vec_input,Function.comp_apply]
  rcases (hw i).lt_or_eq with lt|e
  · exact ⟨0,by rw [map_zero,(red_vanish lt.le).mpr lt,mul_zero]⟩
  rw [eq] at e
  obtain ⟨u,hu⟩ := he.2 _ _ e
  have id : σ u=δ^(degree i)*FreeRows.vec w i := by
    change firstMap σ u=_
    rw [hu,eq,mul_pow,mul_assoc]
  have hu' : A.valuation (σ u)≤1 := by
    rw [id,map_mul,map_pow,he.1,one_pow,one_mul]
    exact hw i
  obtain ⟨b,hb⟩ := captures hs u hu'
  exact ⟨b,by rw [hb,id,lower_weights δ _ he.1 (hw i)]⟩

omit [CharZero K] in
theorem capture_chart [CharZero (ResidueField A)] (hs : supports A.valuation q σ)
    {ρ δ : K} (he : Descends A.valuation (firstMap σ) ρ δ)
    (w : RowInput K) (hw : Compact A.valuation w)
    (eq : ∀ i, FreeRows.vec w i=ρ^(degree i)*firstMap σ (coordinate i))
    (sol : rows (X^32) (reduced A w)=0) :
    ∃ u : RowInput (peakK q), rows (X^32) u=0 ∧
      ∀ i, FreeRows.vec u i=0 ↔ A.valuation (FreeRows.vec w i)<1 := by
  let φ := rat (restrictResidue hs)
  let t := red A δ
  have nt : t≠0 := fun e => ((red_vanish he.1.le).mp e).ne he.1
  choose z hz using fun i => capture_slot hs he w hw i (eq i)
  let u := FreeRows.input z
  have ui : mapInput φ u=dilate t (reduced A w) := by
    apply vec_inj
    rw [natural_vec]
    funext i
    rw [Function.comp_apply,show FreeRows.vec u i=z i from vec_input _ _]
    exact hz i
  have centered_X {L : Type} [Field L] : Centered (X^32 : L[X]) 32 := by
    have h := NormalB.target_top (fun _ : Fin 31 => (0:L))
    simpa [NormalB.target,NormalB.series] using h
  have s := rows_dilate nt centered_X _ sol
  rw [MF25.ReflectionSixthPacket.Dilation.top nt,←ui] at s
  have e := rows_map φ centered_X u
  rw [Polynomial.map_pow,Polynomial.map_X,s] at e
  refine ⟨u,?_,?_⟩
  · funext i
    apply (restrictResidue hs).injective
    change φ _=φ 0
    rw [map_zero]
    exact congrFun e i
  intro i
  rw [←map_eq_zero_iff (restrictResidue hs) (restrictResidue hs).injective,
    show FreeRows.vec u i=z i from vec_input _ _,hz,weight,reduced,vec_input,Function.comp_apply]
  rw [mul_eq_zero_iff_left (pow_ne_zero (degree i) (show red A δ≠0 from nt)),red_vanish (hw i)]

#print axioms capture_slot
#print axioms capture_chart
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
