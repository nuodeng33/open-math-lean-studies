module

public import LogRank.ReverseEntropy

/-! It suffices to seek simultaneous fixed points. At these points
the profit is a difference of two relative entropies with opposite
orientations. Neither input law needs zero entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

def Reciprocal (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (u : X → ℝ) (v : Y → ℝ) : Prop :=
  u = tiltedLaw p (field W v) ∧ v = tiltedLaw q (field (Function.swap W) u)

omit [Nonempty X] [Nonempty Y] in
theorem Reciprocal.swap (e : Reciprocal W p q u v) :
    Reciprocal (Function.swap W) q p v u := ⟨e.2,e.1⟩

omit [Nonempty Y] in
theorem Reciprocal.rows (e : Reciprocal W p q u v) : Law u ∧ ∀ x, 0 < u x := by
  rw [e.1]
  exact ⟨tiltedLaw_law _ _,tiltedLaw_pos _ _⟩

omit [Nonempty X] in
theorem Reciprocal.cols (e : Reciprocal W p q u v) : Law v ∧ ∀ y, 0 < v y :=
  e.swap.rows

omit [Nonempty Y] in
theorem Reciprocal.identity (e : Reciprocal W p q u v) (hp : Law p) (h : ∀ x, 0 < p x)
    (hz : expectation W p v = 0) :
    surplus W p q u v = relative p u - relative v q := by
  rw [surplus_line W h q e.rows.1 v,tilted_reverse hp h hz,← e.1,relative_self,sub_zero]

theorem Reciprocal.reverse (e : Reciprocal (scaledResidual f b p q H) p q u v)
    (hp : Law p) (hq : Law q) (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y) :
    let z := surplus (scaledResidual f b p q H) p q u v
    z = relative p u - relative v q ∧ z = relative q v - relative u p := by
  refine ⟨e.identity hp h ?_,?_⟩
  · rw [scaledResidual,expect_mul,residual_expect _ _ _ hp e.cols.1,difference]
    ring
  have hh := e.swap.identity hq k (by
    rw [expectation_swap,scaledResidual,expect_mul,residual_expect _ _ _ e.rows.1 hq,difference]
    ring)
  rw [surplus,expectation_swap,add_comm (relative v q)] at hh
  exact hh

theorem restrained_iff_peak (hi : 0 < interaction (bad f b) p q) :
    Restrained f b p q H ↔ ∀ u v, Law u → Law v →
      surplus (scaledResidual f b p q H) p q u v ≤ 0 := by
  unfold Restrained
  refine forall_congr' fun u => forall_congr' fun v =>
    forall_congr' fun hu => forall_congr' fun hv => ?_
  rw [surplus,sub_nonpos,scaledResidual,expect_mul,residual_expect _ _ _ hu hv,
    div_mul_eq_mul_div,div_le_iff₀ hi,mul_comm (relative u p + relative v q)]

theorem profitable_iff_reciprocal (hp : Law p) (hq : Law q)
    (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y) (hi : 0 < interaction (bad f b) p q) :
    ¬ Restrained f b p q H ↔ ∃ u v, Reciprocal (scaledResidual f b p q H) p q u v ∧
      relative v q < relative p u ∧ relative u p < relative q v := by
  rw [restrained_iff_peak hi]
  constructor
  · intro hn
    obtain ⟨u,v,e⟩ := peak (scaledResidual f b p q H) p q
    have hc : Reciprocal (scaledResidual f b p q H) p q u v :=
      ⟨e.left_eq h,e.right_eq k⟩
    have ht : 0 < surplus (scaledResidual f b p q H) p q u v :=
      lt_of_not_ge fun he => hn (fun x y hx hy => (e.best _ _ hx hy).trans he)
    obtain ⟨h₁,h₂⟩ := hc.reverse hp hq h k
    exact ⟨u,v,hc,sub_pos.mp (ht.trans_eq h₁),sub_pos.mp (ht.trans_eq h₂)⟩
  rintro ⟨u,v,hc,ht,_⟩ hn
  have hh := hn u v hc.rows.1 hc.cols.1
  exact (not_lt_of_ge hh) ((sub_pos.mpr ht).trans_eq (hc.reverse hp hq h k).1.symm)

end LogRank.Signal
