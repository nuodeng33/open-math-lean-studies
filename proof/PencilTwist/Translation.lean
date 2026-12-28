module
public import PencilTwist.Degree
public import StagesB.Reduce

/-! Translate in the two direction columns over the ground field,
retaining the two discarded leading labels as separate variables. -/
@[expose] public section
namespace MultiplicationBudget.PencilTwist
open StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

variable {R S : Type} [CommRing R] [CommRing S]

theorem recover_pair (s : Swap) (x : V R) : recover s (pair s x) = x := by
  funext i
  rcases lt_trichotomy i (s i) with hi|hi|hi
  · simp [pair,recover,hi,hi.not_gt]
  · simp only [pair,recover,hi.symm,lt_self_iff_false,↓reduceIte]
  · simp [pair,recover,hi,hi.not_gt]

theorem map_value (φ : R →+* S) (y : V R) (j : ℕ) :
    φ (StagesB.value y j) = StagesB.value (φ ∘ y) j := by
  unfold StagesB.value
  split_ifs <;> simp

theorem map_moveY (φ : R →+* S) (y : V R) (s t : R) :
    φ ∘ moveY y s t = moveY (φ ∘ y) (φ s) (φ t) := by
  funext j
  have h : j.val%4 = 0 ∨ j.val%4 = 1 ∨ j.val%4 = 2 ∨ j.val%4 = 3 := by omega
  rcases h with h|h|h|h <;>
    simp only [moveY,Function.comp_apply,h,map_add,map_mul,map_value,map_natCast]

theorem swap_moveY (y : V R) (s t : R) :
    (moveY y s t) ∘ dstSwap = moveY (y ∘ dstSwap) t s := by
  funext j
  fin_cases j <;> norm_num [moveY,StagesB.value,dstSwap] <;> ring

def shifted (y : V R) (s t : R) : V R :=
  recover dstSwap (moveY (pair dstSwap y) ⟨s,t⟩ ⟨s,-t⟩)

theorem map_shifted (φ : R →+* S) (y : V R) (s t : R) :
    φ ∘ shifted y s t = shifted (φ ∘ y) (φ s) (φ t) := by
  rw [shifted,recover_natural,map_moveY,pair_natural,shifted]
  simp [mapPair]

def keepHeads (u y : V R) : V R := fun i => if i.val < 29 then y i else u i

def translate (y : V R) (c : R) : V R :=
  keepHeads y (shifted y (-(y 29*c)) (-(y 30*c)))

def restore (y : V R) (c : R) : V R :=
  shifted (keepHeads 0 y) (y 29*c) (y 30*c)

theorem map_keep (φ : R →+* S) (u y : V R) :
    φ ∘ keepHeads u y = keepHeads (φ ∘ u) (φ ∘ y) := by
  funext i
  simp only [keepHeads,Function.comp_apply]
  split <;> rfl

theorem map_translate (φ : R →+* S) (y : V R) (c : R) :
    φ ∘ translate y c = translate (φ ∘ y) (φ c) := by
  rw [translate,map_keep,map_shifted,translate]
  simp only [map_neg,map_mul,Function.comp_apply]

theorem map_restore (φ : R →+* S) (y : V R) (c : R) :
    φ ∘ restore y c = restore (φ ∘ y) (φ c) := by
  rw [restore,map_shifted,map_keep,restore]
  have he : φ ∘ (0 : V R) = 0 := funext fun _ => map_zero φ
  simp only [he,map_mul,Function.comp_apply]

variable {E : Type} [Field E] [CharZero E]

theorem pair_shifted (y : V E) (s t : E) :
    pair dstSwap (shifted y s t) = moveY (pair dstSwap y) ⟨s,t⟩ ⟨s,-t⟩ := by
  apply pair_recover _ dst_twice
  rw [map_moveY,pair_exchange _ dst_twice,swap_moveY]
  have hp : starRingEnd (Q2 E) ⟨s,t⟩ = ⟨s,-t⟩ := by
    rw [starRingEnd_apply,QuadraticAlgebra.star_mk,zero_mul,add_zero]
  have hm : starRingEnd (Q2 E) ⟨s,-t⟩ = ⟨s,t⟩ := by
    rw [starRingEnd_apply,QuadraticAlgebra.star_mk,zero_mul,add_zero,neg_neg]
  rw [hp,hm]

theorem shifted_back (y : V E) (s t : E) : shifted (shifted y s t) (-s) (-t) = y := by
  rw [shifted,pair_shifted]
  change recover dstSwap (moveY (moveY (pair dstSwap y) ⟨s,t⟩ ⟨s,-t⟩)
    (-(⟨s,t⟩ : Q2 E)) (-(⟨s,-t⟩ : Q2 E))) = y
  rw [target_back,recover_pair]

theorem shifted_heads (y : V E) (s t : E) :
    shifted y s t 29 = y 29+8*s ∧ shifted y s t 30 = y 30 + 8*t := by
  have h := congrFun (pair_shifted y s t) 29
  rw [(translation_head ..).1] at h
  change (⟨shifted y s t 29,shifted y s t 30⟩ : Q2 E) =
    (⟨y 29,y 30⟩ : Q2 E) + 8 * ⟨s,t⟩ at h
  exact ⟨by simpa [QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] using congrArg QuadraticAlgebra.re h,by simpa [QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] using congrArg QuadraticAlgebra.im h⟩

def centeredTarget (y : V E) : V E := shifted y (-(y 29*(8:E)⁻¹)) (-(y 30*(8:E)⁻¹))

theorem centered_heads (y : V E) : centeredTarget y 29 = 0 ∧ centeredTarget y 30 = 0 := by
  unfold centeredTarget
  rw [(shifted_heads ..).1,(shifted_heads ..).2]
  constructor <;> ring

theorem restore_translate (y : V E) : restore (translate y (8:E)⁻¹) (8:E)⁻¹ = y := by
  have h : keepHeads 0 (translate y (8:E)⁻¹) = centeredTarget y := by
    funext i
    by_cases hi : i.val < 29
    · simp only [keepHeads,hi,↓reduceIte,translate]
      rfl
    have hj : i = 29 ∨ i = 30 := by omega
    rcases hj with rfl|rfl
    · exact (centered_heads y).1.symm
    · exact (centered_heads y).2.symm
  rw [restore,h]
  change shifted (centeredTarget y) (y 29*(8:E)⁻¹) (y 30*(8:E)⁻¹) = _
  simpa only [neg_neg,centeredTarget] using
    shifted_back y (-(y 29*(8:E)⁻¹)) (-(y 30*(8:E)⁻¹))

theorem translated_independent (y : V E) (hy : AlgebraicIndependent ℚ y) :
    AlgebraicIndependent ℚ (translate y (8:E)⁻¹) := by
  let z := translate y (8:E)⁻¹
  let p := restore (MvPolynomial.X : V (P 31)) (MvPolynomial.C ((8:ℚ)⁻¹))
  have hp : (fun j => MvPolynomial.aeval z (p j)) = y := by
    let φ := (MvPolynomial.aeval z : P 31 →ₐ[ℚ] E).toRingHom
    have he : φ ∘ MvPolynomial.X = z := funext fun i => MvPolynomial.aeval_X _ _
    have hc : φ (MvPolynomial.C ((8:ℚ)⁻¹)) = (8:E)⁻¹ := by
      simp [φ,map_ofNat]
    change φ ∘ p = _
    rw [show p = restore _ _ from rfl,map_restore,he,hc]
    exact restore_translate y
  exact preimage_independent z p (by rw [hp];exact hy)

#print axioms pair_shifted
#print axioms restore_translate
#print axioms translated_independent
end
end MultiplicationBudget.PencilTwist
