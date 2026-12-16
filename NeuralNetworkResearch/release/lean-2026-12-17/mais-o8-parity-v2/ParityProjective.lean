import ParityPolyGap
import Mathlib.Tactic.FieldSimp

/-! Verification hooks for a fixed weak-guard block of projective branches. -/
noncomputable section
namespace MAIS.CoinLine.Parity.PolySize
open MeasureTheory Set Filter Finset Metric Real
open scoped ENNReal Classical Topology

variable {ι : Type} [Fintype ι] {S : System ι} {H : Bounds S}

variable {F : Point → Point} {A P : Set Point} {d J : Point → ℝ}

theorem projective_convex (hsub : P ⊆ A) (hp : Convex ℝ P)
    (hd : ∀ x ∈ A, 0 < d x)
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      d (a • x + b • y) = a*d x+b*d y ∧
      d (a • x + b • y) • F (a • x + b • y) =
        (a*d x) • F x + (b*d y) • F y) :
    Convex ℝ (F '' P) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t u ht hu he
  let D := t*d y+u*d x
  have hx' := hd x (hsub hx)
  have hy' := hd y (hsub hy)
  have hD : 0 < D := by
    unfold D
    rcases ht.eq_or_lt with h₀|h₁
    · have h : u = 1 := by linarith only [h₀,he]
      rw [←h₀,h,zero_mul,zero_add,one_mul];exact hx'
    · positivity
  let a := t*d y/D
  let b := u*d x/D
  have ha : 0 ≤ a := by unfold a;positivity
  have hb : 0 ≤ b := by unfold b;positivity
  have hab : a+b=1 := by unfold a b;rw [←add_div,div_self hD.ne']
  have hz := hp hx hy ha hb hab
  refine ⟨_,hz,?_⟩
  obtain ⟨hz₁,hz₂⟩ := h _ (hsub hx) _ (hsub hy) _ _ ha hb hab
  have heq : d (a • x + b • y)=d x*d y/D := by
    rw [hz₁]
    unfold a b
    rw [←mul_one (d x*d y),←he]
    ring
  have heq₁ : a*d x = d (a • x + b • y)*t := by rw [heq];unfold a;ring
  have heq₂ : b*d y = d (a • x + b • y)*u := by rw [heq];unfold b;ring
  apply smul_right_injective Point (hd _ (hsub hz)).ne'
  dsimp only
  rw [hz₂,heq₁,heq₂,smul_add,mul_smul,mul_smul]

theorem distortion_of_log {C κ K : ℝ}
    (hk : 0 ≤ K) (hr : C + K*κ ≤ K)
    (hj : ∀ x ∈ A, 0 < J (F x))
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ κ * dist (F x) (F y))
    (hl : ∀ x ∈ A, ∀ y ∈ A, log (J (F x)) - log (J (F y)) ≤ C * dist (F x) (F y)) :
    ∀ x ∈ A, ∀ y ∈ A, J (F x)*exp (K*dist x y) ≤ exp (K*dist (F x) (F y))*J (F y) := by
  intro x hx y hy
  have hp := hj x hx
  have hq := hj y hy
  rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul hp.ne' (exp_pos _).ne',
    Real.log_mul (exp_pos _).ne' hq.ne',log_exp,log_exp]
  linarith only [hl x hx y hy,mul_le_mul_of_nonneg_left (hd x hx y hy) hk,
    mul_le_mul_of_nonneg_right hr (dist_nonneg (x:=F x) (y:=F y))]

end MAIS.CoinLine.Parity.PolySize
