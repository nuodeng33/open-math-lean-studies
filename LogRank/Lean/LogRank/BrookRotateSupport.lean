module

public import LogRank.BrookRotateMarked

/-! Rotated cost times the exact load on the selected outputs, with no ambient degree multiplier. -/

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

theorem part_by_degree {X : ℕ → FieldOf I} (hx : ∀ n, Form n (X n)) (hk : k ≤ d)
    (i : I) :
    sqMean d (part i (∑ n ∈ range (k+1), X n)) =
      ∑ n ∈ range (k+1), sqMean d (part i (X n)) := by
  let L : Matrix I (Unit × Unit) ℝ := Matrix.of fun a _ => if i = a then 1 else 0
  have he (q : FieldOf I) : stream L () q () = part i q := by
    simp [L,stream,ite_smul]
  simpa only [he,bracket_self] using stream_by_degree L () () () hx hx hk

theorem current_support (ht : Cost T 1) (hr : Cost (Exchange.turn T) (δ^2))
    (hδ : 0 ≤ δ) {s : Finset I} (hs : RowSupport T s)
    {X : J → FieldOf I} (hx : ∀ j, Within k (X j)) (hk : k ≤ d) :
    current d T X ≤ vsq d X + δ * ∑ i ∈ s, vsq d (fun j => part i (X j)) := by
  choose Y hy he using fun j => (hx j).decompose
  have hC : current d T X =
      ∑ n ∈ range (k+1), current d T (fun j => Y j n) := by
    unfold current
    rw [sum_comm (s := range _)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm (s := range _)]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm (s := range _)]
    exact sum_congr rfl fun v _ => by
      rw [he j,he l,stream_by_degree T j l v (hy j) (hy l) hk]
  rw [hC]
  refine (sum_le_sum fun n hn => current_form_support ht hr hδ hs (fun j => hy j n)
    ((Nat.le_of_lt_succ (mem_range.mp hn)).trans hk)).trans_eq ?_
  rw [sum_add_distrib,← Finset.mul_sum]
  simp only [vsq]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [he j,sqMean_by_degree (hy j) hk]
  congr 1
  rw [sum_comm,sum_comm (s := s)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [he j,part_by_degree (hy j) hk]

end LogRank.Square.Fast.Brook
