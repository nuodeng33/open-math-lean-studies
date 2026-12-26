import RankCompetition.TR05.Order

/-! A check entirely on the finite limiting expression, using real line
derivatives of its entries. -/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

open Filter NLA.TR06.Segre
open scoped Topology

namespace Pair
variable {p : Entry n} {a b : Fin r}

theorem coordinate_deriv {ι : Type} [Fintype ι] {f : ℝ → EuclideanSpace ℝ ι}
    (hf : HasDerivAt f 0 0) (i : ι) : HasDerivAt (fun s => f s i) 0 0 := by
  have h := (PiLp.hasFDerivAt_apply (𝕜:=ℝ) 2 (f 0) i).comp_hasDerivAt (0:ℝ) hf
  rw [map_zero] at h
  exact h

def Test (a b : Fin r) (x : Space p r) : Prop :=
  ∀ z : Space p r, z (time p a) = 0 →
    (∀ q, HasDerivAt (fun t : ℝ => boundary a b (x + t • z) q) 0 0) → z = 0

theorem transverse_of_test {x : Space p r} (ht : x (time p a) = 0)
    (h : Test a b x) : Transverse a b x := by
  let A := fderiv ℝ (total a b) x
  let B := axis (time p a)
  let C := NLA.TR06.pairedL2Map A B
  have hker (z) (he : C z = 0) : z = 0 := by
    have ha : A z = 0 := congrArg (fun v => v.ofLp.1) he
    have hb : z (time p a) = 0 := congrArg (fun v => v.ofLp.2) he
    apply h z hb
    intro q
    let L := fun t : ℝ => x + t • z
    have hl : HasDerivAt L z 0 := by
      simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const z).const_add x
    have h0 : L 0 = x := by simp [L]
    have hs : HasFDerivAt (total a b) A (L 0) := by
      rw [h0]
      exact ((smooth_total a b).differentiable one_ne_zero x).hasFDerivAt
    have hav := hs.comp_hasDerivAt (0:ℝ) hl
    rw [ha] at hav
    have hc := coordinate_deriv hav q
    have heq : (fun t : ℝ => boundary a b (x + t • z) q) =
        (fun y : Tensor n ℝ => y q) ∘ (total a b ∘ L) := by
      funext t
      have hz : (L t) (time p a) = 0 := by simp [L,ht,hb]
      exact congrArg (fun y : Tensor n ℝ => y q) (total_zero (b:=b) hz).symm
    rw [heq]
    exact hc
  intro y z hyz
  exact sub_eq_zero.mp (hker (y-z) (by rw [map_sub];exact sub_eq_zero.mpr hyz))

end Pair
end RankCompetition.TR05
