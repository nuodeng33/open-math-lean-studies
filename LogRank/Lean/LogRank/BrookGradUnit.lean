module

public import LogRank.BrookGradKernel

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.GradProof

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

variable {H J' : FieldOf I}

theorem bracket_one (d : ℕ) (I : Type) [Fintype I] :
    bracket d (1 : FieldOf I) 1 = 1 := by
  have hp := mean_product (N := d) (fun _ : I => 0) (fun _ => 0)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
  apply Complex.ofReal_injective
  simpa [mean,bracket] using hp

theorem first_vanish (i : I) (hf : Within k F) (hk : k+1 ≤ d)
    (hg : Within n G) (H : FieldOf I) :
    collect (create i (kernel d 1 H)) k F G = 0 := by
  apply Eq.trans _ (collect_zero k F G)
  refine collect_kernel_congr hf hg k ?_
  intro U V hu hv
  rw [create,kernel,← part_adjoint i (Within.one 0) hu (Nat.zero_le _) hk,
    part_one,bracket_zero_left,zero_mul]

theorem merged_one (hg : Within k G) (hh : Within m H) (hk : k+m ≤ d)
    (hj : Within d J') :
    merged d G J' 1 H = bracket d (H*G) J' := by
  unfold merged
  rw [collect_stable (lin_kernel d 1 H) hg _ (by omega)]
  revert hk J'
  refine hg.by_letter (fun l U => ∀ {V}, l+m ≤ d → Within d V →
    collect (kernel d 1 H) l U V = bracket d (H*U) V) ?_ ?_ ?_
  · intro l c V _ _
    rw [collect_const (lin_kernel _ _ _),kernel,bracket_one,one_mul]
    have he : H * (fun _ => (c:ℂ)) = (c:ℂ) • H := by
      funext g
      exact mul_comm _ _
    rw [he,bracket_smul_left]
  · intro l U V hu hv iu iv T hl ht
    rw [((lin_kernel d 1 H).collect l).add hu hv,mul_add,bracket_add_left,
      iu hl ht,iv hl ht]
  intro l U i hu ih V hl hv
  rw [collect_create (lin_kernel d 1 H) i hu hv,
    first_vanish i hu (by omega) hv,zero_add,ih (by omega) ((hv.part i).mono (Nat.sub_le _ _)),
    mul_left_comm H,creation_adjoint i (hh.mul hu) hv (by omega) le_rfl]

end LogRank.Square.Fast.Brook.GradProof
