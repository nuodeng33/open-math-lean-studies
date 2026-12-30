module

public import LogRank.BrookGradCore

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.GradProof

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

variable {B C : Pairing I}

theorem layers_late (hb : LinearFirst B) (hf : Within k F) (G : FieldOf I)
    (hn : k < n) : layers B n F G = 0 := by
  induction n generalizing k F G with
  | zero => omega
  | succ n ih =>
    rw [layers]
    refine sum_eq_zero fun i _ => ?_
    cases k with
    | zero =>
      rw [part_of_zero i hf]
      exact (hb.layers n).zero _
    | succ k => exact ih (hf.part i) _ (by omega)

theorem collect_stable (hb : LinearFirst B) (hf : Within k F) (G : FieldOf I)
    (hn : k ≤ n) : collect B n F G = collect B k F G := by
  unfold collect
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ hn)) ?_
  intro t _ ht
  rw [mem_range] at ht
  rw [layers_late hb hf _ (by omega : k < t),mul_zero]

theorem collect_const (hb : LinearFirst B) (n : ℕ) (c : ℝ) (V : FieldOf I) :
    collect B n (fun _ => (c:ℂ)) V = c * B 1 V := by
  rw [collect_stable hb (Within.const 0 c) _ (Nat.zero_le _)]
  have he : (fun _ : I → ℂ => (c:ℂ)) = (c:ℂ) • (1 : FieldOf I) := by
    funext g
    simp
  rw [he]
  simp only [collect,zero_add,range_one,sum_singleton,Nat.factorial_zero,Nat.cast_one,inv_one,
    layers,one_mul,hb.scale (Within.one 0)]

theorem collect_kernel_congr (hf : Within k F) (hg : Within m G) (n : ℕ)
    (he : ∀ {U V}, Within k U → Within m V → B U V = C U V) :
    collect B n F G = collect C n F G := by
  have h (t : ℕ) (U V : FieldOf I) (hu : Within k U) (hv : Within m V) :
      layers B t U V = layers C t U V := by
    induction t generalizing U V with
    | zero => exact he hu hv
    | succ t ih =>
      rw [layers,layers]
      exact sum_congr rfl fun i _ =>
        ih _ _ ((hu.part i).mono (Nat.sub_le _ _)) ((hv.part i).mono (Nat.sub_le _ _))
  unfold collect
  exact sum_congr rfl fun t _ => by rw [h t F G hf hg]

end LogRank.Square.Fast.Brook.GradProof
