module

public import LogRank.RetainedFields

/-! Both conditional means are close to the same number. The
interaction then has the correct sign at every retained entry. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

variable {e t : ℝ}

structure Regular (f : X → Y → Bool) (b : Bool) (p : X → ℝ) (q : Y → ℝ)
    (e t : ℝ) : Prop where
  pos : 0 < e
  half : 2*e ≤ 1
  low : e ≤ 2*t
  high : t ≤ e
  row : ∀ x, |field (bad f b) q x - t| ≤ e/64
  col : ∀ y, |field (Function.swap (bad f b)) p y - t| ≤ e/64

omit [Nonempty Y] in
theorem Regular.global (hc : Regular f b p q e t) (hp : Law p) :
    |expectation (bad f b) p q - t| ≤ e/64 := by
  have hlo : mean p (fun _ => t-e/64) ≤ mean p (field (bad f b) q) :=
    mean_mono hp fun i => by linarith only [(abs_le.mp (hc.row i)).1]
  have hhi : mean p (field (bad f b) q) ≤ mean p (fun _ => t+e/64) :=
    mean_mono hp fun i => by linarith only [(abs_le.mp (hc.row i)).2]
  have hz (z : ℝ) : mean p (fun _ => z) = z := by
    rw [mean,avg,← sum_mul,hp.total,mul_div_cancel_left₀ _ (by positivity)]
  rw [hz] at hlo hhi
  rw [expectation_field]
  change |mean p (field (bad f b) q) - t| ≤ _
  exact abs_le.mpr ⟨by linarith only [hlo],by linarith only [hhi]⟩

omit [Nonempty Y] in
theorem Regular.offset (hc : Regular f b p q e t) (hp : Law p) (x : X) (y : Y) :
    field (bad f b) q x + field (Function.swap (bad f b)) p y - expectation (bad f b) p q
      ∈ Set.Icc (3*e/8) (2/3) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hc.row x)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hc.col y)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hc.global hp)
  exact ⟨by linarith only [hc.low,hc.pos,h₁,h₃,h₆],
    by linarith only [hc.high,hc.half,h₂,h₄,h₅]⟩

omit [Nonempty Y] in
theorem Regular.signed (hc : Regular f b p q e t) (hp : Law p) (x : X) (y : Y) :
    (f x y = b → 3*e/8 ≤ residual (bad f b) p q x y) ∧
      (f x y ≠ b → residual (bad f b) p q x y ≤ -1/3) := by
  obtain ⟨hl,hu⟩ := hc.offset hp x y
  have he : bad f b x y = if f x y = b then 0 else 1 := SparsePhase.entry f b x y
  rw [residual,he]
  split <;> constructor <;> intro hx <;> first | contradiction | linarith only [hl,hu]

omit [Nonempty X] [Nonempty Y] in
theorem expectation_mono (hp : Law p) (hq : Law q)
    {Z W : X → Y → ℝ} (h : ∀ i j, Z i j ≤ W i j) :
    expectation Z p q ≤ expectation W p q := by
  rw [expectation_field,expectation_field]
  exact mean_mono hp fun i => mean_mono hq fun j => h i j

end LogRank.Signal
