import FirstPeakSixOdd
import FirstPeakEntry

/-! The actual odd scale keeps all competing directions, including the free P₁₁ and the lower linear displacement. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Y : K[X]} {w : RowInput K}

structure Scale (v : Valuation K Γ) (Y : K[X]) (w : RowInput K) (o : K) : Prop where
  nz : o≠0
  small : v o<1
  largest : v o=max (v (Y.coeff 29)) (max (v w.b)
    (max (v w.g) (max (v (entry Y w)) (v w.r))))
  lower : ∀ j : Fin 31, j.val%2=1 → j.val≠29 → v (Y.coeff j.val)<v o

omit [CharZero K] in
theorem compare5 (v : Valuation K Γ) (a b c d r : K) :
    ∃ o, v o=max (v a) (max (v b) (max (v c) (max (v d) (v r)))) := by
  let choose := fun x y : K => if v x≤v y then y else x
  have e (x y : K) : v (choose x y)=max (v x) (v y) := by
    unfold choose
    split
    · exact (max_eq_right ‹_›).symm
    exact (max_eq_left (le_of_not_ge ‹_›)).symm
  exact ⟨choose a (choose b (choose c (choose d r))),by rw [e,e,e,e]⟩

variable [Algebra PencilField K] {A : ValuationSubring K}
    {x : AffineB.Fiber (target K dst₁)} {ρ : K}

theorem odd_value (h : Passage v x ρ) (hc : CenteredAtZero v) (i : Fin 31)
    (hi : i.val%2=1) :
    v ((targetAt x ρ).coeff i.val)=v ρ^(32-i.val)*v (parameter K) := by
  have nz : vars 31 i≠0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (P 31) (L 31))).mpr (MvPolynomial.X_ne_zero i)
  have e : v (constants K i)=1 := hc.unit _ nz
  rw [h.coefficient,target,StagesB.scale,dst₁,hi,pow_one,map_mul,map_mul,e,one_mul,map_pow]

theorem actual_scale (h : Passage A.valuation x ρ) (hc : CenteredAtZero A.valuation)
    (a : A.valuation (inputAt x ρ).a<1) (b : A.valuation (inputAt x ρ).b<1)
    (g : A.valuation (inputAt x ρ).g<1) (f : A.valuation (inputAt x ρ).f=1)
    (t : A.valuation (inputAt x ρ).t≤1) (c : A.valuation (inputAt x ρ).c≤1) :
    ∃ o, Scale A.valuation (targetAt x ρ) (inputAt x ρ) o := by
  let v := A.valuation
  let Y := targetAt x ρ
  let w := inputAt x ρ
  have m := h.model hc
  have p : v (entry Y w)<1 := m.prefix_small hc a b
  have r := m.sixth_r hc a b f g t c
  obtain ⟨o,e⟩ := compare5 v (Y.coeff 29) w.b w.g (entry Y w) w.r
  have y : v (Y.coeff 29)≤v o := by rw [e];exact le_max_left _ _
  have pos : 0<v ρ^3*v (parameter K) :=
    mul_pos (pow_pos (pos_of_ne_zero (v.ne_zero_iff.mpr h.nz)) _)
      (pos_of_ne_zero (v.ne_zero_iff.mpr (parameter_ne K)))
  have k : v (Y.coeff 29)=v ρ^3*v (parameter K) := odd_value h hc 29 (by decide)
  have pn := pos.trans_le (k.symm.trans_le y)
  refine ⟨o,v.ne_zero_iff.mp pn.ne',?_,e,?_⟩
  · rw [e]
    exact max_lt (m.small ⟨29,by decide⟩) (max_lt b (max_lt g (max_lt p r)))
  intro j hj hne
  have e' := odd_value h hc j hj
  change v _=v ρ^(32-j.val)*v (parameter K) at e'
  rw [e',show 32-j.val=(29-j.val)+3 by omega,pow_add,mul_assoc]
  have sm := pow_lt_one₀ zero_le h.small (show 29-j.val≠0 by omega)
  exact (mul_lt_of_lt_one_left pos sm).trans_le (k.symm.trans_le y)

#print axioms compare5
#print axioms odd_value
#print axioms actual_scale
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
