import KSFinalSTransfer

namespace KSFinal
noncomputable section
namespace Signal
open Forms


variable {I N : Type} [Fintype N] [DecidableEq N]
   (F : Family ℚ I (Square ℚ N)) (C : (Square ℚ N)ˣ)
   (hc : C.val.transpose = -C.val)
   (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable [DecidableEq I] [Fintype I] (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)
include hf hd hn

/-- Compression to the self-adjoint centralizer gives only two modes,
    without extending the rational ground field. -/
theorem normal (B : TraceFrame F.Z (tr ℚ N) 4) (j : I)
    (M : Module.End ℚ (Square ℚ N)) (hm : M∈equivariant F j) :
    ∃ u v : ℚ, reduce F C hc B j*M*reduce F C hc B j =
      u • reduce F C hc B j + v • (eraseAxis F j).proj (tr ℚ N) := by
  obtain ⟨u,v,h⟩ := two_modes F C hc hf hd hn B j M hm
  let R := reduce F C hc B j
  let J := adjoint C hc
  let P := (eraseAxis F j).proj (tr ℚ N)
  let Q := R*M*R
  have hp : P * J.mask = P := (eraseAxis F j).proj_mask J (fun i => hf i.val)
    (tr ℚ N) Matrix.trace_mul_comm (adjoint_trace C hc)
  have hp' (x) : P x = P (J.mask x) := (DFunLike.congr_fun hp x).symm
  have ht : ∀ x, x∈LinearMap.ker (Q-(u • R+(v-u) • P)) := by
    apply signs_span F.τ F.τ_involution F.τ_commute
    intro s x hx
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.smul_apply]
    have hy := F.signs_mask J hf s x hx
    have hv := target_value F C hc (fun i => (adjoint_fixed C hc _).mp (hf i))
      hn hd j s _ hy (J.mask_image x)
    have hp'' : P x = if s.card=8 ∧ j∈s then J.mask x else 0 := (hp' x).trans hv
    have hr : R x = if active j s then J.mask x else 0 := reduce_sign F C hc hf B hd hn j s x hx
    by_cases ha : active j s
    · have he' : Q x = Q (J.mask x) := by
        change R (M (R x))=R (M (R (J.mask x)))
        rw [show R (J.mask x)=R x by
          unfold R; rw [reduce_value,reduce_value,J.mask_fixed (J.mask_image x)]]
      rw [he',show Q (J.mask x)=_ from h s ha _ hy (J.mask_image x),hp'',hr,ite_eq_left ha]
      by_cases h8 : s.card=8
      · rw [ite_eq_left h8,ite_eq_left (And.intro h8 ha.1),← add_smul,add_sub_cancel]
      simp [h8]
    · have h8 : ¬(s.card=8 ∧ j∈s) := fun h' => ha ⟨h'.2,Or.inr h'.1⟩
      change R (M (R x))=_
      rw [hr,hp'',ite_eq_right h8,ite_eq_right ha]
      simp
  exact ⟨u,v-u,LinearMap.ext fun x => sub_eq_zero.mp
    (show Q x-(u • R+(v-u) • P) x=0 from LinearMap.mem_ker.mp (ht x))⟩

/-- Actual charges can be arbitrary rational intertwining operators.
    Either a single use is exact, or arbitrary compositions restrict to
    the original background on the marked negative summand. -/
theorem dichotomy (j : I) (W : Set (Module.End ℚ (Square ℚ N)))
    (h : ∀ M∈W, M∈equivariant F j) :
    single (F.zeroReads C hc j) W ((eraseAxis F j).proj (tr ℚ N)) ∨
    ∀ M∈circuits (F.zeroReads C hc j) W,
      lineMask (F.E j) (F.ν j)*M=M*lineMask (F.E j) (F.ν j) ∧
      lineMask (F.E j) (F.ν j)*M*lineMask (F.E j) (F.ν j)∈F.zeroReads C hc j := by
  obtain ⟨B⟩ := (F.nine_center C hc hf hd hn).2.2
  have he := background_equivariant F C hc hf j
  have hh := fun M (hm : M∈equivariant F j) => commutes_mask F C hc hf hd hn j hm
  exact alternative (F.zeroReads C hc j) _ _ _ (F.line_mem C hc j)
    (mask_idem F j) (reduce_mem F C hc B j) (full_corner F C hc hf B hd hn j) W
    (fun _ ha => hh _ (he ha)) (fun _ hm => hh _ (h _ hm))
    (fun M hm a ha b hb => normal F C hc hf hd hn B j _ ((equivariant F j).mul_mem
      ((equivariant F j).mul_mem (he ha) (h M hm)) (he hb)))

end Signal
end
end KSFinal
