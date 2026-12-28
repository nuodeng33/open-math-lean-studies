module

public import LogRank.TwiceBall

/-! Closing the projection estimate on the full input set at the requested length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X : Type} {m D : ℕ} {δ θ L R ε : ℝ}
variable [Fintype Z] {p v : Key Z d → ℝ}

variable {z : X → Z → ℝ} {x : X} {b : ℝ}

theorem double_dot (u : Z → ℝ) (p : Key Z d → ℝ) (L : ℝ) (hr : 1 ≤ R) :
    Jet.eval (R • u) ⬝ᵥ dilate (L*R)⁻¹ p =
      Jet.eval u ⬝ᵥ (damp Z d L *ᵥ p) := by
  have h : R ≠ 0 := (zero_lt_one.trans_le hr).ne'
  apply sum_congr rfl
  intro a _
  rw [eval_scaled,dilate,damp_apply,inv_pow,mul_pow,mul_inv]
  calc
    _ = (R ^ a.val.length * (R ^ a.val.length)⁻¹) *
        (Jet.eval u a * ((L ^ a.val.length)⁻¹ * p a)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ h),one_mul]

theorem close_ball (h : k ≤ d) (hp : DegreeLE p k) (hz : p (empty Z d) = 0)
    (hr : 1 ≤ R) (hb : Ball (R • z) x (truncate h (dilate (L*R)⁻¹ p))
      (show k ≤ d+d by omega) b) (he : b^4 ≤ ε) :
    ∃ g : Key Z (d+d) → ℝ, (∀ i,
      Jet.eval (R • (z i-z x)) ⬝ᵥ g =
        Jet.eval (z i-z x) ⬝ᵥ (damp Z d L *ᵥ p)) ∧ en g^2 ≤ ε := by
  let q := dilate (L*R)⁻¹ p
  let f := prolong (D := d+d) q
  let y := R • z
  let g := Jet.F y x *ᵥ f
  have hm : g ∈ positive y x := (mem_positive _ _).mpr ⟨F_mem _ _ _,F_empty _ _ _⟩
  have hz' : f (empty Z (d+d)) = 0 :=
    (Rounds.prolong_of (Nat.le_add_right d d) q (empty Z d)).trans (shrink_empty _ hz)
  have hd : d ≤ d+d := Nat.le_add_right _ _
  refine ⟨g,?_,?_⟩
  · intro i
    have hx : R • (z i-z x) = y i - y x := smul_sub _ _ _
    change _ ⬝ᵥ (Jet.F y x *ᵥ f) = _
    rw [hx,Compression.adjoint,F_symm,F_eval,sub_dotProduct,one_dot,hz',sub_zero]
    rw [← hx]
    exact (Rounds.prolong_eval hd q _).trans (double_dot _ p L hr)
  apply en_pairing_bound _ hm ((by positivity : 0 ≤ b^4).trans he)
  intro w hw hw'
  obtain ⟨hw₁,hw₂⟩ := (mem_positive _ _).mp hw
  rw [dotProduct_comm,show g = Jet.F y x *ᵥ f by rfl,Compression.adjoint,F_symm,
    F_fix _ _ hw₁ hw₂,dotProduct_comm]
  have h₀ : truncate hd f = q := funext (Rounds.prolong_of hd q)
  rw [← truncate_dot hd (Rounds.prolong_deg _ q) w,h₀]
  have h₁ : DegreeLE q k := shrink_degree _ hp
  rw [← truncate_dot h h₁]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hb w hw hw') 4).trans he

end LogRank.PairTest
