import ProbeTotal

namespace KSProbe
open Matrix
open scoped Classical
variable {K I T P : Type} [Field K] [CharZero K] [Infinite K] [Fintype I] [Fintype T]
  [Fintype P] [DecidableEq I]

/-- A general rank-s deformation. -/
theorem displaced (A R : Matrix I T K) (f g : K) (x c : I → K) (l : I → P → K)
    (V U : Module.End K (P → K)) (b : ℕ)
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : ∀ i, f ^ 2 ≠ x i) (ht : ∀ i, g ^ 2 ≠ x i)
    (hc : ∀ i, c i ≠ 0) (hx : Function.Injective x)
    (hr : Fintype.card I ≤ A.rank + b)
    (hsize : Fintype.card {i : I // l i = 0} + Fintype.card P +
      2 * (R.rank + b) < Fintype.card I)
    (h : ∀ d, probe A (term f x c l 1 1) d = probe (A + R) (term g x c l V U) d) :
    f ^ 2 = g ^ 2 := by
  by_contra hd
  have hm := missing A R _ _ b hr (same A (A + R) _ _ h)
  have he := countLines f g x c l V U hf hg hd hs ht hc hx
  have hp := partitionCount l (term f x c l 1 1) (term g x c l V U)
  have total : Fintype.card I ≤ Fintype.card {i : I // l i = 0} +
      (2 * (R.rank + b) + Fintype.card P) := by
    refine hp.trans (Nat.add_le_add le_rfl (Nat.add_le_add hm ?_))
    have shift {S : Type} {a d : Fintype S} {n : ℕ}
        (hk : @Fintype.card S a ≤ n) : @Fintype.card S d ≤ n := by
      rw [Subsingleton.elim d a]
      exact hk
    exact shift he
  omega

/-- One common shift, including a deficiency of b and arbitrary vanishing evaluations. -/
theorem common (A : Matrix I T K) (θ : T → K) (f g : K) (x c : I → K)
    (l : I → P → K) (V U : Module.End K (P → K)) (b : ℕ)
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : ∀ i, f ^ 2 ≠ x i) (ht : ∀ i, g ^ 2 ≠ x i)
    (hc : ∀ i, c i ≠ 0) (hx : Function.Injective x)
    (hr : Fintype.card I ≤ A.rank + b)
    (hsize : Fintype.card {i : I // l i = 0} + Fintype.card P +
      2 + 2 * b < Fintype.card I)
    (h : ∀ d, probe A (term f x c l 1 1) d =
      probe (A + vecMulVec (fun _ => (1:K)) θ) (term g x c l V U) d) :
    f ^ 2 = g ^ 2 := by
  refine displaced A _ f g x c l V U b hf hg hs ht hc hx hr ?_ h
  have hθ := rank_vecMulVec_le (fun _ : I => (1:K)) θ
  omega

end KSProbe
