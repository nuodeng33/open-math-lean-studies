module

public import LogRank.BrookGradDrop

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.GradProof

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

variable {B : Pairing I}

omit [Fintype I] in
def create (i : I) (B : Pairing I) : Pairing I :=
  fun U V => B (variableAt i * U) V

theorem LinearFirst.create (hb : LinearFirst B) (i : I) : LinearFirst (GradProof.create i B) := by
  constructor
  · intro V
    rw [GradProof.create,mul_zero,hb.zero]
  · intro k m F G hf hg V
    rw [GradProof.create,mul_add,hb.add ((Within.var i).mul hf) ((Within.var i).mul hg)]
    rfl
  · intro k F hf c V
    rw [GradProof.create,mul_smul_comm,hb.scale ((Within.var i).mul hf)]
    rfl

theorem layers_create_step (hb : LinearFirst B) (i : I) (n : ℕ) (hf : Within k F)
    (G : FieldOf I) :
    layers B (n+1) (variableAt i * F) G =
      (∑ j, layers B n (variableAt i * part j F) (part j G)) + layers B n F (part i G) := by
  rw [layers]
  have he (j : I) :
      layers B n (part j (variableAt i * F)) (part j G) =
      layers B n (variableAt i * part j F) (part j G) +
          (if i=j then layers B n F (part j G) else 0) := by
    rw [part_mul j (Within.var i) hf,part_variableAt]
    by_cases h : i=j
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,one_mul,
        (hb.layers n).add hf ((Within.var _).mul (hf.part _)),add_comm]
    rw [ite_eq_right (Ne.symm h),ite_eq_right h,zero_mul,zero_add,add_zero]
  simp only [he,sum_add_distrib,Fintype.sum_ite_eq]

theorem layers_succ (B : Pairing I) (n : ℕ) (F G : FieldOf I) :
    layers B (n+1) F G = ∑ j, layers B n (part j F) (part j G) := rfl

theorem layers_create (hb : LinearFirst B) (i : I) (n : ℕ)
    (hf : Within k F) (hg : Within m G) :
    layers B (n+1) (variableAt i * F) G =
      layers (create i B) (n+1) F G + ((n:ℝ)+1) * layers B n F (part i G) := by
  induction n generalizing k m F G with
  | zero =>
    rw [layers_create_step hb i 0 hf,layers_succ (create i B) 0,Nat.cast_zero,zero_add,one_mul]
    rfl
  | succ n ih =>
    rw [layers_create_step hb i (n+1) hf,layers_succ (create i B) (n+1)]
    have he (j : I) :
        layers B (n+1) (variableAt i * part j F) (part j G) =
          layers (create i B) (n+1) (part j F) (part j G) +
          ((n:ℝ)+1)*layers B n (part j F) (part j (part i G)) := by
      rw [ih (hf.part j) (hg.part j),part_comm i j hg]
    simp only [he,sum_add_distrib,← mul_sum,Nat.cast_add,Nat.cast_one]
    rw [layers_succ B n]
    ring

theorem collect_create (hb : LinearFirst B) (i : I) (hf : Within k F)
    (hg : Within m G) :
    collect B (k+1) (variableAt i * F) G =
      collect (create i B) k F G + collect B k F (part i G) := by
  rw [← collect_stable (hb.create i) hf G (Nat.le_succ k)]
  unfold collect
  rw [sum_range_succ',sum_range_succ' (fun t =>
    (t.factorial:ℝ)⁻¹ * layers (create i B) t F G) (k+1)]
  rw [add_right_comm,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [layers_create hb i t hf hg,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have ht : (t.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
  field_simp

end LogRank.Square.Fast.Brook.GradProof
