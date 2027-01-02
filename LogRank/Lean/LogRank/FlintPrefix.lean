module

public import LogRank.FlintFilter
public import LogRank.JadeOperator

/-! Only the portion outside the chosen early prefix pays full price. A later prefix certifies legality. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Flint

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I : Type} [Fintype Z] [Fintype I] {d h K s : ℕ}
    {u g : Key Z h → ℝ} {F P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {R ρ ε δ α μ η : ℝ}

open Square.Fast.Brook (amp_pow)
variable {i j N : ℕ}

theorem probe_at (hj : j ≤ N) (hf : Contractive F) (he : Arc.G u N j * F = F) :
    Probe u (4^h*16^j) (down Z h * F) := by
  have ha := Arc.G_down_probe u hj
  rw [amp_pow] at ha
  obtain ⟨B,hB,hb⟩ := ha.factor
  refine ⟨projected_short down_short hf,B * F,?_,?_⟩
  · rw [← Matrix.mul_assoc,hB,Matrix.mul_assoc,he]
  simpa only [mul_one] using hb.comp (cost_one hf) (sq_nonneg _)

def prefixPrice (K d h s i j : ℕ) (ρ ε δ μ n : ℝ) :=
  Fold.screenCost K d h s ρ ε δ (4^h*16^i)
    ((4^h*16^i)^2 * (((16:ℝ)^i)^2 * prior h)) μ n (ε^2*(4^h*16^j)^2)

theorem select (ht : Jade.Target P ε u) (ho : Fold.Screen K d s ρ ε δ α g u P)
    (hi : i ≤ N) (hj : j ≤ N) (hf : Contractive F) (he : Arc.G u N j * F = F)
    (hμ : Angle.mass (F - Arc.G u N i * F) ≤ μ) {n : ℝ} (hn : Angle.mass F ≤ n) :
    α^(2*s) * en (read (down Z h * F) (concat g g) s) ≤
      prefixPrice K d h s i j ρ ε δ μ n := by
  have ha := Arc.G_down_probe u hi
  rw [amp_pow] at ha
  obtain ⟨B,hB,hb⟩ := ha.factor
  let D := Arc.G u N i * F
  have hd : Contractive D := projected_short (Arc.G_short _ _ _) hf
  have hc := probe_at hj hf he
  have hm : Angle.mass D ≤ ((16:ℝ)^i)^2 * prior h :=
    (adv_mass_right hf _).trans (Jade.prefix_mass ht.small hi)
  have hk : Angle.mass (down Z h * F - hankel u * (B * D)) ≤ μ := by
    rw [← Matrix.mul_assoc,hB,Matrix.mul_assoc]
    have h₀ : Arc.G u N i * D = D := by
      unfold D
      rw [← Matrix.mul_assoc,Arc.G_sq]
    rw [h₀,← Matrix.mul_sub]
    exact (adv_mass_left down_short _).trans hμ
  have hbd : Cost (B * D) ((4^h * (16:ℝ)^i)^2) := by
    simpa only [mul_one] using hb.comp (cost_one hd) (sq_nonneg _)
  exact ho _ hc.short hc.empty _ _ _ _ _ _ hbd
    ((hb.frobenius D).trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))) hk
    ((adv_mass_left down_short _).trans hn) (by positivity) (hc.projected_cost ht.close)

end LogRank.Flint
