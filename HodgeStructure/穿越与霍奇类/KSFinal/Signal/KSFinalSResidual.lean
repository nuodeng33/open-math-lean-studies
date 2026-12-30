import KSFinalSEquivariant

namespace KSFinal
noncomputable section
namespace Signal
open Forms


variable {I N : Type} [Fintype N] [DecidableEq N]
   (F : Family ℚ I (Square ℚ N)) (C : (Square ℚ N)ˣ)
   (hc : C.val.transpose = -C.val)
   (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable [DecidableEq I] [Fintype I]

omit [Fintype I] [DecidableEq I] in
theorem mask_idem (j : I) :
    lineMask (F.E j) (F.ν j) * lineMask (F.E j) (F.ν j) =
    lineMask (F.E j) (F.ν j) := by
  apply LinearMap.ext
  intro x
  let D := lineMask (F.E j) (F.ν j)
  have h : F.τ j (D x) = -(D x) := by
    unfold D
    rw [F.line_conj,map_smul,map_sub,F.τ_involution,← smul_neg,neg_sub]
  change lineMask (F.E j) (F.ν j) (D x) = D x
  rw [F.line_conj,h,sub_neg_eq_add,← two_smul ℚ,inv_smul_smul₀ (by norm_num : (2:ℚ)≠0)]

theorem signs_word (s : Finset I) (hs : s.card%2=0) :
    F.signs s (F.word s).val := by
  intro i
  rw [F.word_sign,show Family.label s = s by simp [Family.label,hs]]

theorem residual (j : I) {M : Module.End ℚ (Square ℚ N)}
    (hm : M∈equivariant F j) (s : Finset I) (x : Square ℚ N)
    (hx : F.signs s x) (hs : s.card%2=0) :
    ∃ y, F.shared j y ∧ M x=(F.word s).val*y := by
  let u := F.word s
  let y := (u⁻¹).val*M x
  have he : u.val*y=M x := Units.mul_inv_cancel_left u _
  have hu : F.signs s u.val := signs_word F s hs
  refine ⟨y,?_,he.symm⟩
  intro i hi k hk
  have ht : F.τ i (F.τ k (u.val*y))=M (F.τ i (F.τ k x)) := by
    rw [he,pair_conjugation F j hm i hi k hk]
  rw [F.τ_mul,F.τ_mul,hu k,hx k] at ht
  have hh : F.τ i (F.τ k y)=y := by
    apply u.isUnit.mul_left_cancel
    rw [he]
    by_cases h : i∈s <;> by_cases hl : k∈s <;>
      simpa [h,hl,hu i,hx i] using ht
  exact ((congrArg (F.τ i) hh).symm.trans (F.τ_involution i _))

variable (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)
include hf hd hn

theorem odd_zero (s : Finset I) (x : Square ℚ N) (hx : F.signs s x)
    (hs : ¬s.card%2=0) : x=0 :=
  F.nine_odd (adjoint C hc) hf (F.common_scalar C hc hf (Or.inr hd) hn)
    hd s x hx (by omega)

theorem commutes_mask (j : I) {M : Module.End ℚ (Square ℚ N)}
    (hm : M∈equivariant F j) :
    lineMask (F.E j) (F.ν j) * M = M * lineMask (F.E j) (F.ν j) := by
  let D := lineMask (F.E j) (F.ν j)
  have ht : ∀ x, x∈LinearMap.ker (D*M-M*D) := by
    apply signs_span F.τ F.τ_involution F.τ_commute
    intro s x hx
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    change D (M x) = M (D x)
    by_cases he : s.card%2=0
    · obtain ⟨y,hy,hu⟩ := residual F j hm s x hx he
      have hy' := (F.τ_fixed j y).mpr (F.shared_commutes C hc hf hd hn j 1
        (by rw [one_mul,mul_one]) (fun z _ => by rw [one_mul,mul_one]) y hy).2
      unfold D
      rw [F.line_sign j s x hx,F.line_conj,hu,F.τ_mul,hy',signs_word F s he j]
      by_cases h : j∈s
      · rw [ite_eq_left h,ite_eq_left h,hu,neg_mul,sub_neg_eq_add,← two_smul ℚ,
          inv_smul_smul₀ (by norm_num : (2:ℚ)≠0)]
      rw [ite_eq_right h,ite_eq_right h,sub_self,smul_zero,map_zero]
    · rw [odd_zero F C hc hf hd hn s x hx he]
      simp
  exact LinearMap.ext fun x => sub_eq_zero.mp
    (show (D*M) x-(M*D) x=0 from LinearMap.mem_ker.mp (ht x))

end Signal
end
end KSFinal
