module

public import LogRank.BrookGradLetter

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.GradProof

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

def kernel (d : ℕ) (F H : FieldOf I) : Pairing I :=
  fun G J => bracket d F G * bracket d H J

def merged (d : ℕ) (G J : FieldOf I) : Pairing I :=
  fun F H => collect (kernel d F H) d G J

theorem lin_kernel (d : ℕ) (F H : FieldOf I) : LinearFirst (kernel d F H) := by
  constructor
  · intro V
    rw [kernel,bracket_zero_right,zero_mul]
  · intro _ _ U V _ _ W
    simp only [kernel,bracket_add_right,add_mul]
  intro _ U _ c V
  simp only [kernel,bracket_smul_right,mul_assoc]

theorem lin_merged (d : ℕ) (G J : FieldOf I) : LinearFirst (merged d G J) := by
  constructor
  · intro V
    have he : kernel d 0 V = (fun _ _ => 0) := by
      funext U J
      rw [kernel,bracket_zero_left,zero_mul]
    rw [merged,he,collect_zero]
  · intro _ _ X Y _ _ V
    have he : kernel d (X+Y) V = fun U W => kernel d X V U W + kernel d Y V U W := by
      funext U W
      rw [kernel,bracket_add_left,add_mul]
      rfl
    rw [merged,he,collect_add]
    rfl
  intro _ X _ c V
  have he : kernel d ((c:ℂ) • X) V = fun U W => c * kernel d X V U W := by
    funext U W
    rw [kernel,bracket_smul_left,mul_assoc]
    rfl
  rw [merged,he,collect_scale]
  rfl

variable {H J' : FieldOf I}

theorem shift_kernel (i : I) (hf : Within k F) (hk : k+1 ≤ d) (hg : Within d G)
    (H J' : FieldOf I) (t : ℕ) :
    layers (kernel d (variableAt i * F) H) t G J' =
      layers (kernel d F H) t (part i G) J' := by
  induction t generalizing G J' with
  | zero =>
    change bracket d (variableAt i * F) G * bracket d H J' =
      bracket d F (part i G) * bracket d H J'
    rw [creation_adjoint i hf hg hk le_rfl]
  | succ t ih =>
    rw [layers_succ,layers_succ]
    refine sum_congr rfl fun j _ => ?_
    rw [ih ((hg.part j).mono (Nat.sub_le _ _)),part_comm i j hg]

theorem shift_merged (i : I) (hf : Within k F) (hk : k+1 ≤ d) (hg : Within d G)
    (H J' : FieldOf I) :
    merged d G J' (variableAt i * F) H = merged d (part i G) J' F H := by
  unfold merged collect
  exact sum_congr rfl fun _ _ => by rw [shift_kernel i hf hk hg]

theorem gate_merged (i : I) (hf : Within k F) (hk : k+1 ≤ d) (hg : Within d G)
    (hh : Within m H) (J' : FieldOf I) :
    collect (create i (merged d G J')) k F H =
      collect (merged d (part i G) J') k F H :=
  collect_kernel_congr hf hh k (fun hu _ => shift_merged i hu hk hg _ _)

end LogRank.Square.Fast.Brook.GradProof
