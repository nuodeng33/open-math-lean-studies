module

public import LogRank.ArcGateExpand

/-! The gated product formula is exact on every input pair fitting the truncation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

open GateProof

theorem gate_pair (hg : Gᵀ = G) (hb : ∀ i a b, B i (a,b) = B i (b,a))
    (h : Fits f g) :
    shared (bent B * G) *ᵥ Moment.tens f g =
      gate B G *ᵥ Moment.tens ((bundle Z d)ᵀ *ᵥ f) ((bundle Z d)ᵀ *ᵥ g) := by
  rw [shared_pair,transpose_mul,hg,← mulVec_mulVec,bent,transpose_sub,
    transpose_smul,transpose_mul,transpose_transpose,sub_mulVec,smul_mulVec,
    ← mulVec_mulVec,forked_product hb h,stem_product]
  rw [gate,← mulVec_mulVec,sub_mulVec,← mulVec_mulVec,kron_tens,
    firstArm_bundle,firstArm_bundle,sub_mulVec,← mulVec_mulVec,sub_add_eq_sub_sub]

theorem gate_on (hg : Gᵀ = G) (hb : ∀ i a b, B i (a,b) = B i (b,a))
    {a b : Key Z d} (h : a.val.length + b.val.length ≤ d) (i : Key Z d) :
    shared (bent B * G) i (a,b) =
    (gate B G * kronecker (bundle Z d)ᵀ (bundle Z d)ᵀ) i (a,b) := by
  have hf : Fits (Pi.single a (1:ℝ)) (Pi.single b (1:ℝ)) := by
    intro x y hx hy
    have hx' : x = a := by by_contra he; simp [he] at hx
    have hy' : y = b := by by_contra he; simp [he] at hy
    exact hx' ▸ hy' ▸ h
  have hs : Moment.tens (Pi.single a (1:ℝ)) (Pi.single b (1:ℝ)) =
      Pi.single (a,b) (1:ℝ) := by
    funext ⟨x,y⟩
    simp [Moment.tens,Pi.single_apply,mul_ite,ite_and]
    split_ifs <;> rfl
  have he := gate_pair hg hb hf
  rw [← kron_tens,mulVec_mulVec,hs,mulVec_single_one,mulVec_single_one] at he
  exact congrFun he i

end LogRank.Square.Fast.Arc
