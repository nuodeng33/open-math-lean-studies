import KSFinalYCollapse

namespace KSFinal
noncomputable section
namespace Layer
open Criterion
open Forms

variable {N : Type} [Fintype N] [DecidableEq N]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (C : (Square ℚ N)ˣ) (hc : C.val.transpose = -C.val)
    (H : Subalgebra ℚ (Square ℚ N))


variable (W : Set (Four N)) (hρ : invariant C hc H)
    (hp : ∀ p∈W, Alt p) (hh : ∀ p∈W, horizontal C hc H p)

include hρ

theorem unpack_cheap {M : Op N} (h : M∈free C hc H) : unpack C M∈tier C hc H W :=
  (le_sup_left : products C hc H ≤ tier C hc H W) (image_free C hc H hρ h)

include hp hh

theorem one_word {p : Four N} (hw : p∈W) {M R : Op N}
    (hM : M∈pattern C hc H) (hR : R∈pattern C hc H) :
    unpack C (M*(measure C hc p*R))∈tier C hc H W := by
  rcases pre_pattern C hc H hρ p (hp _ hw) (hh _ hw) R hR with h|⟨a,ha,b,hb,h⟩
  · exact unpack_cheap C hc H W hρ ((free C hc H).mul_mem (pattern_cheap _ _ _ hM) h)
  rw [h,← mul_assoc]
  rcases post_pattern C hc H p (hp _ hw) (hh _ hw) M hM with e|⟨u,hu,v,hv,e⟩
  · exact unpack_cheap C hc H W hρ ((free C hc H).mul_mem e (entry_allow _ _ _ _ _ ha hb))
  rw [e,mul_assoc,unpack_val,all_slots C hc,kernel_read C hc (hp _ hw)]
  apply (tier C hc H W).smul_mem
  apply (le_sup_right : orbit H W ≤ tier C hc H W)
  apply alt_closed H W hp
  exact Submodule.subset_span ⟨p,hw,_,hρ _ hu,_,hv,_,hρ _ hb,_,ha,rfl⟩

theorem one_parallel {p : Four N} (hw : p∈W) {M R : Op N}
    (hM : M∈free C hc H) (hR : R∈free C hc H) :
    unpack C (M*(measure C hc p*R))∈tier C hc H W := by
  have hu := normal _ _ _ hρ hM
  have hv := normal _ _ _ hρ hR
  clear hM hR
  induction hu using Submodule.span_induction with
  | mem A ha =>
    induction hv using Submodule.span_induction with
    | mem B hb => exact one_word C hc H W hρ hp hh hw ha hb
    | zero => rw [mul_zero,mul_zero,map_zero];exact (tier C hc H W).zero_mem
    | add B D _ _ hb hd =>
      rw [mul_add,mul_add,map_add]
      exact (tier C hc H W).add_mem hb hd
    | smul t B _ hb =>
      rw [mul_smul_comm,mul_smul_comm,map_smul]
      exact (tier C hc H W).smul_mem _ hb
  | zero => rw [zero_mul,map_zero];exact (tier C hc H W).zero_mem
  | add A D _ _ ha hd =>
    rw [add_mul,map_add]
    exact (tier C hc H W).add_mem ha hd
  | smul t A _ ha =>
    rw [smul_mul_assoc,map_smul]
    exact (tier C hc H W).smul_mem _ ha

theorem one_necessary {M : Op N} (hM : M∈linearDepth C hc H W) :
    unpack C M∈tier C hc H W := by
  induction hM using Submodule.span_induction with
  | mem A ha =>
    rcases ha with ha|⟨p,hw,B,hB,D,hD,rfl⟩
    · exact unpack_cheap C hc H W hρ ha
    exact one_parallel C hc H W hρ hp hh hw hB hD
  | zero => rw [map_zero];exact (tier C hc H W).zero_mem
  | add A D _ _ ha hd =>
    rw [map_add]
    exact (tier C hc H W).add_mem ha hd
  | smul t A _ ha =>
    rw [map_smul]
    exact (tier C hc H W).smul_mem _ ha

/-- Arbitrarily many parallel measurements with all free pre- and
    post-processors. Only the sequential depth is limited to one. -/
theorem characterisation (q : Four N) (ha : Alt q) :
    measure C hc q∈linearDepth C hc H W ↔ q∈tier C hc H W := by
  constructor
  · intro h
    have hu := one_necessary C hc H W hρ hp hh h
    rwa [retraction C hc ha] at hu
  exact tier_suffices C hc H W hρ hp ha

end Layer
end
end KSFinal
