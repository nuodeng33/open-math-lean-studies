import FirstRank.Specialize
import FirstRank.Residual7
import FirstRank.Residual11
import FirstRank.Residual13
import FirstRank.Macaulay

/-! The largest kernel chart. The argument uses valuation subrings
of the field with one extra independent coordinate. A putative pole
would give a nonzero projective point of the three leading forms. -/
namespace MultiplicationBudget.BReflection.FirstRank
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 23000
variable {E : Type} [Field E] [CharZero E]

theorem bounded_triple (z : Point E) (u : E) (H : Kernel z) (hm : z.m=1)
    (V : ValuationSubring E) (hq : ∀ q : ℚ, algebraMap ℚ E q ∈ V)
    (h : ∀ i, parameters z u i ∈ V) : z.A ∈ V ∧ z.K ∈ V ∧ u ∈ V := by
  let x := (![z.A,z.K,u] : Fin 3 → E)
  suffices ∀ i, x i ∈ V from ⟨this 0,this 1,this 2⟩
  by_contra! hn
  obtain ⟨t,v,ht,hv,j,hj⟩ := scale_triple V x hn
  let ρ := IsLocalRing.residue V
  let κ := IsLocalRing.ResidueField V
  let b : ℚ →+* V := (algebraMap ℚ E).codRestrict V hq
  let : CharZero κ := by
    let : Algebra ℚ κ := (ρ.comp b).toAlgebra
    exact charZero_of_injective_algebraMap (algebraMap ℚ κ).injective
  let w := weighted z (t:E)
  have hw : Kernel w := H.rescale _
  have h₀ : w.A ∈ V := by
    have he : (v 0 : E) = w.A := by simpa [w,weighted,x] using hv 0
    rw [←he];exact (v 0).property
  have h₁ : w.K ∈ V := by
    have he : (v 1 : E) = w.K := by simpa [w,weighted,x] using hv 1
    rw [←he];exact (v 1).property
  have h₂ : (v 2 : E) = u*(t:E) := hv 2
  have h₂' : u*(t:E) ∈ V := by rw [←h₂];exact (v 2).property
  have hi : IntegralPoint V w := parameters_bounded V w (u*(t:E)) hw hm hq
    (parameters_scaled V z u t h) h₀ h₁ h₂'
  let y := integralPoint V w hi
  let r := liftPoint ρ y
  have hr : Kernel r := (integral_kernel V w hi hw).map ρ
  have hm' : r.m=1 := by
    have he : y.m=1 := Subtype.ext hm
    change ρ y.m=1
    rw [he,map_one]
  have hs : Sliced r (ρ (v 2)) := boundary_sliced V z u t ht h hi _ h₂
  obtain ⟨hA,hK,hu⟩ := no_slice_zero r.A r.K (ρ (v 2)) (residual7 r _ hr hm' hs)
    (residual11 r _ hr hm' hs) (residual13 r _ hr hm' hs)
  have e₀ : v 0 = y.A := by
    apply Subtype.ext
    change (v 0:E) = w.A
    simpa [w,weighted,x] using hv 0
  have e₁ : v 1 = y.K := by
    apply Subtype.ext
    change (v 1:E) = w.K
    simpa [w,weighted,x] using hv 1
  apply hj
  fin_cases j
  · change ρ (v 0) = 0
    rw [e₀]
    exact hA
  · change ρ (v 1) = 0
    rw [e₁]
    exact hK
  · exact hu

theorem wide_impossible (z : Point E) (H : Kernel z) (hm : z.m=1)
    (hi : AlgebraicIndependent ℚ (fixed z)) : False := by
  let L := RatFunc E
  let g := algebraMap E L
  let u : L := RatFunc.X
  let w := liftPoint g z
  have hw : Kernel w := H.map g
  have hm' : w.m=1 := (congrArg g hm).trans (map_one g)
  have ht : AlgebraicIndependent ℚ (Sum.elim (fun _ : Unit => u) (fixed w)) := by
    rw [show fixed w = g ∘ fixed z from (fixed_natural g z).symm]
    exact extended hi
  obtain ⟨V,hq,h,j,hj⟩ := cut (parameters w u) _ ht (by simp)
  obtain ⟨hA,hK,hu⟩ := bounded_triple w u hw hm' V hq h
  have hz := parameters_bounded V w u hw hm' hq h hA hK hu
  apply hj
  cases j with
  | inl => exact hu
  | inr i =>
    have he := fixed_natural (SubringClass.subtype V) (integralPoint V w hz)
    rw [integral_point_eq] at he
    change fixed w i ∈ V
    rw [←he]
    exact (fixed (integralPoint V w hz) i).property

#print axioms bounded_triple
#print axioms wide_impossible
end
end MultiplicationBudget.BReflection.FirstRank
