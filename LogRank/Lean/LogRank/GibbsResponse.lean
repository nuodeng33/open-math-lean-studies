module

public import LogRank.SignalTransform

/-! Exactly optimizing the choice on one side of the table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

def response (f : X → Y → Bool) (b : Bool) (p : X → ℝ) (q : Y → ℝ)
    (H : ℕ) (u : X → ℝ) (y : Y) :=
  (H:ℝ) / interaction (bad f b) p q * field (Function.swap (residual (bad f b) p q)) u y

theorem response_avg (f : X → Y → Bool) (b : Bool) (p : X → ℝ) (q : Y → ℝ)
    (H : ℕ) (hu : Law u) (hv : Law v) :
    avg (fun y => v y * response f b p q H u y) =
      (H:ℝ) / interaction (bad f b) p q * difference (bad f b) p q u v := by
  rw [← residual_expect _ _ _ hu hv,← expectation_swap (residual (bad f b) p q),
    expectation_field]
  unfold response avg
  rw [← mul_div_assoc,mul_sum]
  exact congrArg (fun z : ℝ => z / Fintype.card Y)
    (sum_congr rfl fun _ _ => by ring)

theorem restrained_iff_transform (h : ∀ y, 0 < q y) (hi : 0 < interaction (bad f b) p q) :
    Restrained f b p q H ↔
      ∀ u, Law u → transform q (response f b p q H u) ≤ relative u p := by
  have he (u : X → ℝ) (hu : Law u) (v : Y → ℝ) (hv : Law v) :
      avg (fun y => v y * response f b p q H u y) ≤ relative u p + relative v q ↔
      (H:ℝ) * difference (bad f b) p q u v ≤
        interaction (bad f b) p q * (relative u p + relative v q) := by
    rw [response_avg _ _ _ _ _ hu hv,div_mul_eq_mul_div,div_le_iff₀ hi,mul_comm
      (relative u p + relative v q)]
  exact ⟨fun ht u hu => (transform_le_iff h _ _).mpr
    (fun v hv => (he u hu v hv).mpr (ht u v hu hv)),
    fun ht u v hu hv => (he u hu v hv).mp ((transform_le_iff h _ _).mp (ht u hu) v hv)⟩

theorem profitable_response (h : ∀ y, 0 < q y) (hi : 0 < interaction (bad f b) p q)
    (hu : Law u) (hg : relative u p < transform q (response f b p q H u)) :
    let v := tiltedLaw q (response f b p q H u)
    Law v ∧ (∀ y, 0 < v y) ∧
    interaction (bad f b) p q * (relative u p + relative v q) <
      (H:ℝ) * difference (bad f b) p q u v := by
  refine ⟨tiltedLaw_law _ _,tiltedLaw_pos _ _,?_⟩
  have hv := tiltedLaw_law q (response f b p q H u)
  have he := transform_identity h (response f b p q H u) hv
  rw [relative_self,response_avg _ _ _ _ _ hu hv,div_mul_eq_mul_div] at he
  rw [mul_comm (interaction (bad f b) p q),← lt_div_iff₀ hi]
  linarith only [he,hg]

end LogRank.Signal
