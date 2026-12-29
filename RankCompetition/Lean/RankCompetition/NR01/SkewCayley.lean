module

public import RankCompetition.NR01.SkewPencil
public import RankCompetition.NR01.SkewProjection

/-!
From an unrestricted nonnegative factorization to a single absolute-value equation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Real
open RankCompetition.NR01.Odd.Gon
open scoped Classical
namespace RankCompetition.NR01.Skew

variable {r n : ℕ}

lemma half_difference {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y*x = 0) :
    |(2:ℝ)⁻¹ * (x-y)| = x - (2:ℝ)⁻¹ * (x-y) := by
  rcases mul_eq_zero.mp h with h|h
  · rw [h,sub_zero,abs_of_nonneg (by positivity)]
    ring
  · rw [h,zero_sub,abs_of_nonpos (by linarith)]
    ring

/-- The linear solve assigns the centered vertex to a half-difference.
Both linear maps are defined even off the span of the solutions. -/
theorem of_factors (hn : 3 ≤ n) (hf : Factors (slack n) r) :
    ∃ D : System (tan (theta n)) r, D.Fills n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p⟩ := balanced hn hf
  obtain ⟨R,hR,hpair,huniq⟩ := resolve (tan (theta n)) p.P p.W
  let M : Vec r →ₗ[ℝ] Vec r := R - LinearMap.id
  let L := p.P.comp R
  have hm (b : Vec r) : M b + b = R b := sub_add_cancel _ _
  have hmass (b : Vec r) : p.m ⬝ᵥ (M b + b) = 0 := by
    rw [hm]
    exact p.orth hn _ (hR b)
  have hlaw (b d : Vec r) :
      (M b - b) ⬝ᵥ (M d + d) = - form (tan (theta n)) (L b) (L d) := by
    rw [hm]
    change (R b - b - b) ⬝ᵥ R d = - form (tan (theta n)) (p.P (R b)) (p.P (R d))
    rw [sub_dotProduct,sub_dotProduct]
    linarith [hpair b _ (hR d)]
  let D : System (tan (theta n)) r := ⟨p.m,p.pos,p.diag hn,M,L,hmass,hlaw⟩
  refine ⟨D,?_⟩
  intro i
  let b : Vec r := (2:ℝ)⁻¹ • (p.X i - p.Y i)
  have he : R b = p.X i - p.m := by
    apply huniq _ _ (p.mem i)
    intro z hz
    have hs := p.transfer hn i z hz
    rw [sub_dotProduct] at hs
    rw [map_sub,p.mean_zero hn,sub_zero,p.read hn,sub_dotProduct]
    unfold b
    rw [smul_dotProduct,smul_eq_mul,sub_dotProduct]
    linarith
  refine ⟨b,⟨?_,?_⟩,?_⟩
  · change p.m ⬝ᵥ b = 0
    unfold b
    rw [dotProduct_smul,dotProduct_sub,p.right hn,dotProduct_comm p.m,p.left hn,sub_self,
      smul_zero]
  · intro k
    change |b k| = p.m k + ((R b - b) k)
    rw [he,Pi.sub_apply,Pi.sub_apply,show b k = (2:ℝ)⁻¹*(p.X i k-p.Y i k) from rfl,
      half_difference (p.x_nn i k) (p.y_nn i k) (p.separate i k)]
    ring
  · change p.P (R b) = root i
    rw [he,map_sub,p.mean_zero hn,sub_zero,p.read hn]

end RankCompetition.NR01.Skew
