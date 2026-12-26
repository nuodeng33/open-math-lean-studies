module

public import RA18.SparseIndexChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pass from the original row system to a weighted chart while
transporting the exterior quadratic form. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

theorem start_chart (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hc : I.card = r) (hi : Wins A w I) (hn : ¬ Two (gap A w Iᶜ)) :
    ∃ Q : Chart ι r, ¬ Two (fun x => sq (Q.Tᵀ *ᵥ x) - sq x) := by
  obtain ⟨u,B,hb,hu⟩ := Positive.basis_exists hm.full hm.pos hc hi
  let a := fun i => Real.sqrt (w (u i))
  have hp (i) : 0 < a i := Real.sqrt_pos.mpr (hm.pos _)
  let D : Frame r r := diagonal (fun i => (a i)⁻¹)
  have hd : IsUnit D := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y he
    funext i
    have he' := congrFun he i
    rw [show D = diagonal _ from rfl,mulVec_diagonal,mulVec_diagonal] at he'
    exact mul_left_cancel₀ (inv_ne_zero (hp i).ne') he'
  let N := A*B*D
  have hg (S) (x) : gap N w S x = gap A w S (B *ᵥ (D *ᵥ x)) := by
    simp only [N,gap,cost,← mulVec_mulVec]
  have hh : Wins N w I := by
    intro x
    apply sub_nonneg.mp
    change 0 ≤ gap N w I x
    rw [hg]
    exact sub_nonneg.mpr (hi _)
  have hs (x : Fin r → ℝ) (i : Fin r) : Real.sqrt (w (u i)) * (N *ᵥ x) (u i) = x i := by
    change a i * ((A*B*D) *ᵥ x) (u i) = x i
    rw [← mulVec_mulVec,hu,show D = diagonal _ from rfl,mulVec_diagonal,
      ← mul_assoc,mul_inv_cancel₀ (hp i).ne',one_mul]
  let Q : Chart ι r := ⟨N,w,I,u,(hm.change hb).change hd,ht,hh,hs⟩
  refine ⟨Q,?_⟩
  rintro ⟨x,y,hxy⟩
  apply hn
  refine ⟨B *ᵥ (D *ᵥ x),B *ᵥ (D *ᵥ y),fun a b h => ?_⟩
  have hx : 0 < gap N w Iᶜ (a • x+b • y) := by
    change 0 < gap Q.A Q.w Q.J (a • x+b • y)
    rw [Q.outside_form]
    exact hxy a b h
  rw [hg,mulVec_add,mulVec_smul,mulVec_smul,mulVec_add,mulVec_smul,mulVec_smul] at hx
  exact hx

omit [DecidableEq ι] in
theorem sign_gap {a : ι → ℝ} (ha : ∀ i, (a i)^2=1)
    (b : Fin r → ℝ) (S : Finset ι) (x : Fin r → ℝ) :
    gap (signs a b A) w S x = gap A w S (reflect b x) := by
  simp only [gap,cost,signs_apply,reflect,mul_pow,ha,one_mul]

omit [DecidableEq ι] in
theorem signed_minimum {a : ι → ℝ} {b : Fin r → ℝ}
    (ha : ∀ i, (a i)^2=1) (hb : ∀ i, (b i)^2=1) (hm : Minimum A w) :
    Minimum (signs a b A) w := by
  refine ⟨?_,hm.pos,?_,hm.least⟩
  · intro x y he
    rw [signs_apply,signs_apply] at he
    have ht := congrArg (reflect a) he
    rw [reflect_twice ha,reflect_twice ha] at ht
    have hv := congrArg (reflect b) (hm.full ht)
    rwa [reflect_twice hb,reflect_twice hb] at hv
  intro S hc
  obtain ⟨x,hx,hg⟩ := hm.lost S hc
  exact ⟨reflect b x,reflect_zero hb hx,by rw [sign_gap ha,reflect_twice hb];exact hg⟩

end RA18.Weight.Index
