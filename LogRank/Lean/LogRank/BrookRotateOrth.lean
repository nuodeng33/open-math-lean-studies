module

public import LogRank.BrookRotateHom

/-! Separate homogeneous degrees before and after the derivative contraction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

variable {X Y : ℕ → FieldOf I}

private theorem sum_orthogonal {s : Finset ℕ}
    (ho : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → bracket d (X a) (Y b) = 0) :
    bracket d (∑ n ∈ s, X n) (∑ n ∈ s, Y n) =
      ∑ n ∈ s, bracket d (X n) (Y n) := by
  rw [bracket_sum_left]
  refine sum_congr rfl fun n hn => ?_
  rw [bracket_sum_right]
  exact sum_eq_single_of_mem n hn fun m hm hne => ho n hn m hm (Ne.symm hne)

theorem sqMean_by_degree (hx : ∀ n, Form n (X n)) (hk : k ≤ d) :
    sqMean d (∑ n ∈ range (k+1), X n) = ∑ n ∈ range (k+1), sqMean d (X n) := by
  simp only [← bracket_self]
  refine sum_orthogonal (fun n hn m hm hne => ?_)
  rw [mem_range] at hn hm
  obtain ⟨U,hu⟩ := hx n
  obtain ⟨V,hv⟩ := hx m
  rw [← hu,← hv]
  exact bracket_poly_zero (by omega) (by omega) hne

omit [Fintype J] [Fintype V] in
theorem stream_by_degree (T : Matrix I (V × J) ℝ) (j l : J) (v : V)
    (hx : ∀ n, Form n (X n)) (hy : ∀ n, Form n (Y n)) (hk : k ≤ d) :
    bracket d (stream T l (∑ n ∈ range (k+1), X n) v)
      (stream T j (∑ n ∈ range (k+1), Y n) v) =
      ∑ n ∈ range (k+1), bracket d (stream T l (X n) v) (stream T j (Y n) v) := by
  have hu (n) (hn : n ∈ range (k+1)) : n ≤ k := by rw [mem_range] at hn; omega
  rw [stream_sum T l v _ (fun n hn => Within.form (hu n hn) (hx n)),
    stream_sum T j v _ (fun n hn => Within.form (hu n hn) (hy n))]
  refine sum_orthogonal (fun n hn m hm hne => ?_)
  rw [mem_range] at hn hm
  cases n with
  | zero => rw [stream_const T l v (hx 0),bracket_zero_left]
  | succ n =>
    cases m with
    | zero => rw [stream_const T j v (hy 0),bracket_zero_right]
    | succ m =>
      obtain ⟨U,hU⟩ := stream_form T l v (hx (n+1))
      obtain ⟨V,hV⟩ := stream_form T j v (hy (m+1))
      rw [← hU,← hV]
      exact bracket_poly_zero (by omega) (by omega) (by omega)

end LogRank.Square.Fast.Brook
