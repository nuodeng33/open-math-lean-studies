module

public import LogRank.BrookGradOperator

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.GradProof

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

structure Dual (d : ℕ) (P : FieldOf I) (T : FieldOf I → FieldOf I) : Prop where
  stable : ConstantOp T
  central : ∀ {L}, ConstantOp L → ∀ {F}, Within d F → T (L F) = L (T F)
  eval : ∀ {F}, Within d F → bracket d 1 (T F) = bracket d P F

theorem dual_exists (hf : Within k F) (hk : k ≤ d) :
    ∃ T, Dual d F T := by
  revert hk
  refine hf.by_letter (fun n U => n ≤ d → ∃ T, Dual d U T) ?_ ?_ ?_
  · intro n c _
    refine ⟨fun V => (c:ℂ) • V,ConstantOp.id.smul c,?_,?_⟩
    · intro L hl V hv
      exact (hl.scale hv c).symm
    intro V hv
    have he : (fun _ : I → ℂ => (c:ℂ)) = (c:ℂ) • (1 : FieldOf I) := by
      funext g
      simp
    rw [he,bracket_smul_left,bracket_smul_right]
  · intro n U V hu hv iu iv hn
    obtain ⟨T,ht⟩ := iu hn
    obtain ⟨S,hs⟩ := iv hn
    refine ⟨fun W => T W + S W,ht.stable.plus hs.stable,?_,?_⟩
    · intro L hl W hw
      rw [ht.central hl hw,hs.central hl hw,hl.add (ht.stable.within hw) (hs.stable.within hw)]
    intro W hw
    rw [bracket_add_right,bracket_add_left,ht.eval hw,hs.eval hw]
  intro n U i hu iu hn
  obtain ⟨T,ht⟩ := iu (by omega)
  refine ⟨fun V => T (part i V),ht.stable.after (.letter i),?_,?_⟩
  · intro L hl V hv
    rw [← hl.commute hv,ht.central hl ((hv.part i).mono (Nat.sub_le _ _))]
  intro V hv
  rw [ht.eval ((hv.part i).mono (Nat.sub_le _ _)),creation_adjoint i hu hv hn le_rfl]

variable {P : FieldOf I} {T : FieldOf I → FieldOf I}

theorem Dual.layers (ht : Dual d P T) (hf : Within d F) (hg : Within d G) (n : ℕ) :
    GradProof.layers (kernel d P P) n F G =
      GradProof.layers (kernel d 1 1) n (T F) (T G) := by
  induction n generalizing F G with
  | zero =>
    change bracket d P F * bracket d P G = bracket d 1 (T F) * bracket d 1 (T G)
    rw [ht.eval hf,ht.eval hg]
  | succ n ih =>
    rw [layers_succ,layers_succ]
    refine sum_congr rfl fun i _ => ?_
    rw [ih ((hf.part i).mono (Nat.sub_le _ _)) ((hg.part i).mono (Nat.sub_le _ _)),
      ht.stable.commute hf,ht.stable.commute hg]

theorem Dual.merged (ht : Dual d P T) (hf : Within d F) (hg : Within d G) :
    GradProof.merged d F G P P = bracket d (T F) (T G) := by
  have he : GradProof.merged d F G P P = GradProof.merged d (T F) (T G) 1 1 := by
    unfold GradProof.merged collect
    exact sum_congr rfl fun t _ => by rw [ht.layers hf hg]
  rw [he,merged_one (ht.stable.within hf) (Within.one 0) (by omega)
    (ht.stable.within hg),one_mul]

end LogRank.Square.Fast.Brook.GradProof
