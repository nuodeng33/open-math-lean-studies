module

public import LogRank.BrookWick

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.GradProof

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

abbrev Pairing (I : Type) := FieldOf I → FieldOf I → ℝ

structure LinearFirst (B : Pairing I) : Prop where
  zero : ∀ V, B 0 V = 0
  add : ∀ {k m : ℕ} {F G : FieldOf I}, Within k F → Within m G →
    ∀ V, B (F+G) V = B F V + B G V
  scale : ∀ {k : ℕ} {F : FieldOf I}, Within k F →
    ∀ (c : ℝ) V, B ((c:ℂ) • F) V = c * B F V

def layers (B : Pairing I) : ℕ → Pairing I
  | 0 => B
  | t+1 => fun F G => ∑ i, layers B t (part i F) (part i G)

def collect (B : Pairing I) (n : ℕ) (F G : FieldOf I) :=
  ∑ t ∈ range (n+1), (t.factorial:ℝ)⁻¹ * layers B t F G

variable {B C : Pairing I}

theorem LinearFirst.layers (hb : LinearFirst B) (n : ℕ) :
    LinearFirst (GradProof.layers B n) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    constructor
    · intro V
      simp only [GradProof.layers,part_zero,ih.zero,sum_const_zero]
    · intro k m F G hf hg V
      rw [GradProof.layers,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [part_add i hf hg,ih.add (hf.part i) (hg.part i)]
    · intro k F hf c V
      rw [GradProof.layers,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [part_smul i hf,ih.scale (hf.part i)]

theorem LinearFirst.collect (hb : LinearFirst B) (n : ℕ) :
    LinearFirst (GradProof.collect B n) := by
  constructor
  · intro V
    simp only [GradProof.collect,fun t => (hb.layers t).zero V,mul_zero,sum_const_zero]
  · intro k m F G hf hg V
    simp only [GradProof.collect,fun t => (hb.layers t).add hf hg V,mul_add,sum_add_distrib]
  · intro k F hf c V
    rw [GradProof.collect,GradProof.collect,mul_sum]
    exact sum_congr rfl fun t _ => by rw [(hb.layers t).scale hf,mul_left_comm]

theorem layers_add (B C : Pairing I) (n : ℕ) (F G : FieldOf I) :
    layers (fun U V => B U V + C U V) n F G = layers B n F G + layers C n F G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih => simp only [layers,ih,sum_add_distrib]

theorem collect_add (B C : Pairing I) (n : ℕ) (F G : FieldOf I) :
    collect (fun U V => B U V + C U V) n F G = collect B n F G + collect C n F G := by
  simp only [collect,layers_add,mul_add,sum_add_distrib]

theorem layers_scale (B : Pairing I) (c : ℝ) (n : ℕ) (F G : FieldOf I) :
    layers (fun U V => c * B U V) n F G = c * layers B n F G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih => simp only [layers,ih,mul_sum]

theorem collect_scale (B : Pairing I) (c : ℝ) (n : ℕ) (F G : FieldOf I) :
    collect (fun U V => c * B U V) n F G = c * collect B n F G := by
  rw [collect,collect,mul_sum]
  exact sum_congr rfl fun t _ => by rw [layers_scale,mul_left_comm]

theorem collect_zero (n : ℕ) (F G : FieldOf I) :
    collect (fun _ _ => 0) n F G = 0 := by
  simpa only [zero_mul] using collect_scale (fun _ _ => (1:ℝ)) 0 n F G

end LogRank.Square.Fast.Brook.GradProof
