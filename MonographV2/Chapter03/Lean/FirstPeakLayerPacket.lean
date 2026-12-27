import FirstPeakLayerApply
import FirstPeakSixHead

/-! Normalize the unit sixth slot by a root in the geometric field. The fourth-slot ratio will be read only after the root cancels. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket
namespace FiniteLayer
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] [IsAlgClosed K]
    {A : ValuationSubring K} {x : AffineB.Fiber (target K dst₁)} {ρ : K}

theorem prepare (h : Passage A.valuation x ρ) (hc : CenteredAtZero A.valuation)
    (hf : A.valuation (inputAt x ρ).f=1)
    (he : ∀ i, A.valuation (entries (inputAt x ρ) (ρ^3*target K dst₁ 29) i)<1) :
    ∃ δ : K, Prepared A δ (targetAt x δ) (inputAt x δ) ∧
      A.valuation (inputAt x δ).c=A.valuation (inputAt x ρ).c := by
  let w := inputAt x ρ
  have fn : w.f≠0 := A.valuation.ne_zero_iff.mp (hf.trans_ne one_ne_zero)
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq w.f⁻¹ (by decide : 0<6)
  have un : A.valuation l=1 := by
    have e : A.valuation l^6=1^6 := by
      rw [←map_pow,hl,map_inv₀,show A.valuation w.f=1 from hf,inv_one,one_pow]
    exact (pow_left_inj₀ zero_le zero_le (by decide : (6:ℕ)≠0)).mp e
  have ln := A.valuation.ne_zero_iff.mp (un.trans_ne one_ne_zero)
  let δ := l*ρ
  let y := ρ^3*target K dst₁ 29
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
  have cs : A.valuation (inputAt x δ).c=A.valuation (inputAt x ρ).c := by
    rw [data_eq]
    exact same 12 w.c
  refine ⟨δ,⟨m,dn,ds,cp,?_,?_⟩,cs⟩
  · rw [data_eq]
    change l^6*w.f=1
    rw [hl,inv_mul_cancel₀ fn]
  have y' : (targetAt x δ).coeff 29=l^3*y := by
    rw [show (targetAt x δ).coeff 29=δ^3*target K dst₁ 29 from cp 29]
    unfold δ y
    rw [mul_pow,mul_assoc]
  intro i
  rw [data_eq,y']
  have unit (k : ℕ) (z : K) : A.valuation (l^k*z/(l^3*y))=A.valuation (z/y) := by
    rw [map_div₀,same,same,map_div₀]
  fin_cases i
  · exact (same 2 w.a).trans_lt (he 0)
  · change A.valuation (l^3*w.b/(l^3*y)-2/5)<1
    rw [mul_div_mul_left _ _ (pow_ne_zero _ ln)]
    exact he 1
  · exact (same 4 w.d).trans_lt (he 2)
  · exact (same 10 w.s).trans_lt (he 3)
  · exact (unit 7 w.g).trans_lt (he 4)
  · exact (same 4 w.x).trans_lt (he 5)
  · exact (same 8 w.t).trans_lt (he 6)
  · exact (same 8 w.u).trans_lt (he 7)
  exact (unit 11 w.r).trans_lt (he 8)

theorem normalize (h : Passage A.valuation x ρ) (hc : CenteredAtZero A.valuation)
    (hf : A.valuation (inputAt x ρ).f=1) (hj : A.valuation (inputAt x ρ).c≤1)
    (he : ∀ i, A.valuation (entries (inputAt x ρ) (ρ^3*target K dst₁ 29) i)<1) :
    ∃ δ : K, Physical A δ (targetAt x δ) (inputAt x δ) := by
  obtain ⟨δ,m,eq⟩ := prepare h hc hf he
  exact ⟨δ,m,eq.trans_le hj⟩

#print axioms prepare
#print axioms normalize
end FiniteLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! On an actual odd-inertia place with integral quartic and constant, the sixth chart belongs to the packet. The eighth coefficient may tie. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail FiniteLayer
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] [IsAlgClosed K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem Passage.sixth_packet (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (ho : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ)
    (ha : A.valuation ((highCoeffs (original K σ).val).atScale ρ).a<1)
    (hb : A.valuation ((highCoeffs (original K σ).val).atScale ρ).b<1)
    (hg : A.valuation (ρ^7*(originalRows (original K σ).val).G)<1)
    (hf : A.valuation (ρ^6*(originalRows (original K σ).val).F)=1)
    (ht : A.valuation (ρ^8*(originalRows (original K σ).val).t)≤1)
    (hj : A.valuation (ρ^12*(originalRows (original K σ).val).c)≤1) :
    packet A.valuation (original K σ) := by
  rcases h.sixth_origin hc ha hb hg hf ht with p|⟨x,u,d,s,t,g,_,r,b⟩
  · exact p
  exfalso
  let y := ρ^3*target K dst₁ 29
  let w := inputAt (original K σ) ρ
  have pos : 0<A.valuation y := zero_le.trans_lt g
  have sizes : ∀ i, A.valuation (entries w y i)<1 := by
    intro i
    fin_cases i
    · exact ha
    · exact b
    · exact d
    · exact s
    · change A.valuation (w.g/y)<1
      rw [map_div₀,div_lt_one₀ pos]
      exact g
    · exact x
    · exact t
    · exact u
    change A.valuation (w.r/y)<1
    rw [map_div₀,div_lt_one₀ pos]
    exact r
  obtain ⟨δ,m⟩ := FiniteLayer.normalize h hc hf hj sizes
  exact impossible hc hs ho m

#print axioms Passage.sixth_packet
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
