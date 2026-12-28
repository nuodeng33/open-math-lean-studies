module

public import StructureCompetition.SignedGluing.InputBound

/-!
# Uniform row estimates in reciprocal coordinates

SIGNED-GLUING.md (5). This estimate needs bounds on A,C,D only.
The two independent perturbations are s and the signed ratio.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

structure RowClose (e : ℝ) (R S : Rows) : Prop where
  p : |R.p-S.p| ≤ e
  i : |R.i-S.i| ≤ e
  j : |R.j-S.j| ≤ e
  x : |R.x-S.x| ≤ e
  y : |R.y-S.y| ≤ e
  z : |R.z-S.z| ≤ e

def chartFactor (K : ℝ) := 1+K+K^2

variable {K e : ℝ}

theorem chartFactor_one (hK : 0 ≤ K) : 1 ≤ chartFactor K := by
  unfold chartFactor
  linarith only [hK,sq_nonneg K]

theorem RowClose.mono {R S : Rows} (h : RowClose e R S) {f : ℝ} (hf : e ≤ f) :
    RowClose f R S :=
  ⟨h.p.trans hf,h.i.trans hf,h.j.trans hf,h.x.trans hf,h.y.trans hf,h.z.trans hf⟩

theorem chart_move {P Q : Prefix} {A C₁ D t s : ℝ}
    (hA : |A| ≤ K) (hC : |C₁| ≤ K) (hD : |D| ≤ K)
    (hu : |P.u-Q.u| ≤ e) (hv : |P.v-Q.v| ≤ e)
    (ht : |t-s| ≤ e) (hr : |residue P/t-residue Q/s| ≤ e) :
    RowClose (chartFactor K*e) (chartRows P A C₁ D t) (chartRows Q A C₁ D s) := by
  have hK := (abs_nonneg _).trans hA
  have he := (abs_nonneg _).trans ht
  have p : 0 ≤ chartFactor K * e :=
    mul_nonneg (zero_le_one.trans (chartFactor_one hK)) he
  have b (u v x : ℝ) (h : |u-v| ≤ e) (hx : |x| ≤ K) :
      |A*(u+x*t)-A*(v+x*s)| ≤ chartFactor K * e := by
    rw [show A*(u+x*t)-A*(v+x*s)=A*((u-v)+x*(t-s)) by ring,abs_mul]
    apply (mul_le_mul hA (abs_add_le _ _) (abs_nonneg _) hK).trans
    rw [abs_mul]
    have m := mul_le_mul hx ht (abs_nonneg _) hK
    unfold chartFactor
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h m) hK,he]
  refine ⟨?_,b _ _ _ hu hC,b _ _ _ hv hD,?_,?_,?_⟩
  · change |A^2*t-A^2*s| ≤ _
    rw [← mul_sub,abs_mul,abs_sq,← sq_abs]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg A) hA 2) ht (abs_nonneg _)
      (sq_nonneg K)).trans (mul_le_mul_of_nonneg_right (show K^2 ≤ chartFactor K by unfold chartFactor;linarith) he)
  · simpa [chartRows] using p
  · simpa [chartRows] using p
  change |(P.v*C₁+P.u*D)/2-residue P/t+C₁*D*t/2-
      ((Q.v*C₁+Q.u*D)/2-residue Q/s+C₁*D*s/2)| ≤ _
  rw [show (P.v*C₁+P.u*D)/2-residue P/t+C₁*D*t/2-
      ((Q.v*C₁+Q.u*D)/2-residue Q/s+C₁*D*s/2) =
      ((P.v-Q.v)*C₁+(P.u-Q.u)*D)/2-(residue P/t-residue Q/s)+C₁*D*(t-s)/2 by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := abs_add_le ((P.v-Q.v)*C₁) ((P.u-Q.u)*D)
  rw [abs_mul,abs_mul] at h₁
  have h₂ := h₁.trans (add_le_add (mul_le_mul hv hC (abs_nonneg _) he)
    (mul_le_mul hu hD (abs_nonneg _) he))
  have h₃ := mul_le_mul (mul_le_mul hC hD (abs_nonneg _) hK) ht
    (abs_nonneg _) (mul_nonneg hK hK)
  unfold chartFactor
  linarith only [hr,h₂,h₃,mul_nonneg (sq_nonneg K) he]

end
end StructureCompetition.SignedGluing
