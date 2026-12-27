import FirstPeakThinUnitFifth
import FirstPeakLayerEnd

/-! Normalize the geometric sixth unit while preserving all valuations. Rule out the reciprocal quartic, then use the finite and polar constant results at the original odd place. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail IsLocalRing MF25.ReflectionSixthPacket
noncomputable section
set_option maxHeartbeats 4900000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {ρ : K}

theorem Model.active (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (labels : ∀ i : Fin 31, Y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (nr : ρ≠0) (sr : A.valuation ρ<1)
    (b : A.valuation w.b<1) (g : A.valuation w.g<1) :
    ∃ o, Tenth.Active A Y w o := by
  let v := A.valuation
  have p : v (entry Y w)<1 := Tenth.small_p h hc b
  obtain ⟨o,e⟩ := Direction.compare5 v (Y.coeff 29) w.b w.g (entry Y w) (entry Y w)
  rw [max_self] at e
  have y : v (Y.coeff 29)≤v o := by rw [e];exact le_max_left _ _
  have pos : 0<v ρ^3*v (parameter K) :=
    mul_pos (pow_pos (v.pos_iff.mpr nr) _) (v.pos_iff.mpr (parameter_ne K))
  have odd (i : Fin 31) (hi : i.val%2=1) :
      v (Y.coeff i.val)=v ρ^(32-i.val)*v (parameter K) := by
    rw [labels,target,StagesB.scale,dst₁,hi,pow_one,map_mul,map_mul,
      FiniteLayer.unit_coeff hc,one_mul,map_pow]
  have k : v (Y.coeff 29)=v ρ^3*v (parameter K) := odd 29 (by decide)
  have pn := pos.trans_le (k.symm.trans_le y)
  refine ⟨o,v.pos_iff.mp pn,?_,e,?_⟩
  · rw [e]
    exact max_lt (h.small ⟨29,by decide⟩) (max_lt b (max_lt g p))
  intro i hi hne
  rw [odd i hi,show 32-i.val=(29-i.val)+3 by omega,pow_add,mul_assoc]
  have sm := pow_lt_one₀ zero_le sr (show 29-i.val≠0 by omega)
  exact (mul_lt_of_lt_one_left pos sm).trans_le (k.symm.trans_le y)

variable [IsAlgClosed K] {x : AffineB.Fiber (target K dst₁)}
theorem Passage.sixth_quartic (hc : CenteredAtZero A.valuation)
    (h : Passage A.valuation x ρ)
    (ha : A.valuation (inputAt x ρ).a<1)
    (hb : A.valuation (inputAt x ρ).b<1)
    (hf : A.valuation (inputAt x ρ).f=1) : A.valuation (inputAt x ρ).t≤1 := by
  by_contra! high
  let w := inputAt x ρ
  have fn : w.f≠0 := A.valuation.ne_zero_iff.mp (hf.trans_ne one_ne_zero)
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq w.f⁻¹ (by decide : 0<6)
  have un : A.valuation l=1 := by
    have e : A.valuation l^6=1^6 := by
      rw [←map_pow,hl,map_inv₀,show A.valuation w.f=1 from hf,inv_one,one_pow]
    exact (pow_left_inj₀ zero_le zero_le (by decide : (6:ℕ)≠0)).mp e
  have ln := A.valuation.ne_zero_iff.mp (un.trans_ne one_ne_zero)
  let δ := l*ρ
  have dn : δ≠0 := mul_ne_zero ln h.nz
  have ds : A.valuation δ<1 := by rw [show δ=l*ρ from rfl,map_mul,un,one_mul];exact h.small
  have cp (j : Fin 31) : (targetAt x δ).coeff j.val=δ^(32-j.val)*target K dst₁ j := by
    rw [targetAt,Dilation.exact_slot dn 32 j.val (by omega)]
    exact congrArg (δ^(32-j.val)* ·) (congrFun ((AffineB.output_iff x.val _).mp x.property) j)
  have data_eq : inputAt x δ=dilate l w := by
    unfold δ w inputAt dilate
    simp only [mul_pow,mul_assoc]
  have same (k : ℕ) (p : K) : A.valuation (l^k*p)=A.valuation p := by
    rw [map_mul,map_pow,un,one_pow,one_mul]
  have z := h.model hc
  have a : A.valuation (inputAt x δ).a≤1 := by rw [data_eq];exact (same 2 _).trans_le z.a
  have b : A.valuation (inputAt x δ).b≤1 := by rw [data_eq];exact (same 3 _).trans_le z.b
  have d : A.valuation (inputAt x δ).d≤1 := by rw [data_eq];exact (same 4 _).trans_le z.d
  have f : A.valuation (inputAt x δ).f≤1 := by rw [data_eq];exact (same 6 _).trans_le z.f
  have g : A.valuation (inputAt x δ).g≤1 := by rw [data_eq];exact (same 7 _).trans_le z.g
  have m : Model A.valuation (targetAt x δ) (inputAt x δ) := by
    refine ⟨Dilation.centered dn (AffineB.F_top x.val) (by decide),?_,a,b,d,f,g,
      rows_dilate dn (AffineB.F_top x.val) _ (original_rows x.val)⟩
    intro j
    rw [cp,GeometricMass.target_eq]
    exact Six.small_times _ (by rw [map_pow];exact pow_lt_one₀ zero_le ds (by omega)) (hc.bound _)
  have ha' : A.valuation (inputAt x δ).a<1 := by rw [data_eq];exact (same 2 _).trans_lt ha
  have hb' : A.valuation (inputAt x δ).b<1 := by rw [data_eq];exact (same 3 _).trans_lt hb
  have hf' : (inputAt x δ).f=1 := by
    rw [data_eq]
    change l^6*w.f=1
    rw [hl,inv_mul_cancel₀ fn]
  have ht' : 1<A.valuation (inputAt x δ).t := by
    rw [data_eq]
    exact high.trans_eq (same 8 w.t).symm
  have hg' : A.valuation (inputAt x δ).g<1 :=
    g.lt_of_ne (fun e => Thin.UnitPhase.no_tie m hc ha' hb' hf' e cp ds)
  obtain ⟨o,s⟩ := m.active hc cp dn ds hb' hg'
  have k := Thin.Support.window s m hc ha' hb' hf' hg' ht'
  exact Thin.UnitPhase.excluded hc cp ds k dn ha'

theorem Passage.sixth_smaller (hc : CenteredAtZero A.valuation)
    (h : Passage A.valuation x ρ)
    (ha : A.valuation (inputAt x ρ).a<1)
    (hb : A.valuation (inputAt x ρ).b<1)
    (hf : A.valuation (inputAt x ρ).f=1) : A.valuation (inputAt x ρ).g<1 :=
  (h.model hc).g.lt_of_ne fun e =>
    ((h.model hc).fifth hc ha hb e).not_ge (h.sixth_quartic hc ha hb hf)

variable {q : FirstPlaces} {σ : FirstEmb K}
theorem Passage.sixth_all (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (ho : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ)
    (ha : A.valuation ((highCoeffs (original K σ).val).atScale ρ).a<1)
    (hb : A.valuation ((highCoeffs (original K σ).val).atScale ρ).b<1)
    (hf : A.valuation (ρ^6*(originalRows (original K σ).val).F)=1) :
    packet A.valuation (original K σ) := by
  exact h.sixth_bounded_quartic hc hs ho ha hb (h.sixth_smaller hc ha hb hf)
    hf (h.sixth_quartic hc ha hb hf)

#print axioms Model.active
#print axioms Passage.sixth_quartic
#print axioms Passage.sixth_smaller
#print axioms Passage.sixth_all
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

