module

public import LogRank.BrookPolyCoefficient

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

theorem Within.part (hf : Within k F) (i : I) : Within (k-1) (Brook.part i F) := by
  induction hf with
  | @form n F hn hu =>
    obtain ⟨U,hU,rfl⟩ := hu.rep
    cases n with
    | zero => rw [poly_empty,part_const]; exact .zero _
    | succ n =>
      rw [part_poly i hU]
      have hh : Within n (poly (fun y => U (Match.cons i y))) := within_poly _
      simpa only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] using
        (hh.mono (show n ≤ k-1 by omega)).smul ((n:ℝ)+1)
  | add hf hg ih ig => rw [part_add i hf hg]; exact .add ih ig

theorem part_comm (i j : I) (hf : Within k F) :
    part i (part j F) = part j (part i F) := by
  induction hf with
  | @form n F hn hu =>
    obtain ⟨U,hU,rfl⟩ := hu.rep
    cases n with
    | zero => rw [poly_empty,part_const,part_const,part_zero,part_zero]
    | succ n =>
      rw [part_poly j hU,part_poly i hU,part_smul i (within_poly _),part_smul j (within_poly _)]
      cases n with
      | zero => rw [poly_empty,poly_empty _,part_const,part_const]
      | succ n =>
        rw [part_poly i (inv_cons hU j),part_poly j (inv_cons hU i)]
        rw [funext (inv_first_two hU j i)]
  | add hf hg ih ig =>
    rw [part_add i hf hg,part_add j hf hg,part_add i (hf.part _) (hg.part _),
      part_add j (hf.part _) (hg.part _),ih,ig]

theorem part_of_zero (i : I) (hf : Within 0 F) : part i F = 0 := by
  induction hf with
  | @form n F hn hu =>
    obtain ⟨U,rfl⟩ := hu
    have he : n = 0 := by omega
    subst n
    rw [poly_empty,part_const]
  | add hf hg ih ig => rw [part_add i hf hg,ih,ig,add_zero]

omit [Fintype I] in
theorem part_one (i : I) : part i (1 : FieldOf I) = 0 := part_const i 1

theorem Within.smul_real (hf : Within k F) (c : ℝ) : Within k (c • F) := by
  have he : c • F = (c:ℂ) • F := by funext g; exact Complex.real_smul
  rw [he]
  exact hf.smul _

theorem part_smul_real (i : I) (hf : Within k F) (c : ℝ) :
    part i (c • F) = c • part i F := by
  have he (U : FieldOf I) : c • U = (c:ℂ) • U := by funext g; exact Complex.real_smul
  rw [he,he,part_smul i hf]

end LogRank.Square.Fast.Brook
