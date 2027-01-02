module

public import LogRank.NimbusLeak

/-! Only one late-band weight enters the price of all slots in a physical matrix test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nimbus

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N j : ℕ}
    {u g : Key Z h → ℝ} {P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {r a b R ρ ε δ α μ η ξ : ℝ} {τ : T → ℝ} {old F : T → Op Z h}
open Mica
variable {A B C : Op Z h} {M D t R₀ R₁ : ℝ} {m l : ℕ}

def ceilingAt (h l : ℕ) (ξ M D : ℝ) :=
  2 * (reg l * D + 64 * Skylark.amplitude h M * Jade.scale h ξ)

theorem ceiling_nn (h l : ℕ) (ξ M : ℝ) (hd : 0 ≤ D) :
    0 ≤ ceilingAt h l ξ M D := by
  have ha := (zero_le_one.trans (Skylark.amplitude_large h M))
  have hb := Jade.scale_nn h ξ
  have hc := (reg_pos l).le
  unfold ceilingAt
  positivity

theorem ceiling_read (hf : Jade.Input m k α η ξ g P) (hu : Jade.Target P ε u)
    (hl : Jade.Active h l ε η) (he : kernel u * B = A) (hh : Contractive A)
    (hb : Cost B D) (hd : 0 ≤ D) (hm : Angle.mass A ≤ M) (hs : 1 ≤ s) (ht : s ≤ h) :
    α^(2*s) * en (read (down Z h * A) g s) ≤ 160^s * ceilingAt h l ξ M D := by
  let E := Arc.G u l l
  let X := read (down Z h * A) g s
  let Y := read (down Z h * (E*A)) g s
  have ho : E * (E*A) = E*A := by rw [← Matrix.mul_assoc,Arc.G_sq u l l]
  have ha := Skylark.subspace hf hu (le_refl l) hl _ (projected_short (Arc.G_short _ _ _) hh) ho s hs ht
  have hm' : Skylark.amplitude h (Angle.mass (E*A)) ≤ Skylark.amplitude h M := by
    have h₀ := (adv_mass_left (Arc.G_short u l l) A).trans hm
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl h₀) (by positivity))) (by norm_num)
  have hY : α^(2*s) * en Y ≤ 160^s * (64 * Skylark.amplitude h M * Jade.scale h ξ) := by
    rw [← mul_assoc]
    exact ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm' (by norm_num)) (by positivity)) (Jade.scale_nn _ _))
  have hX : α^(2*s) * en (X-Y) ≤ 160^s * (reg l * D) :=
    (read_offset hf.damped hf.one ht he hh hb hd l).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (mul_nonneg (reg_pos _).le hd))
  have hx : en X ≤ 2*(en (X-Y)+en Y) := by simpa using en_add (X-Y) Y
  have hα := zero_le_one.trans hf.one
  apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ α^(2*s))).trans
  rw [mul_left_comm,mul_add,ceilingAt,mul_left_comm (160^s:ℝ),mul_add ((160:ℝ)^s)]
  exact mul_le_mul_of_nonneg_left (add_le_add hX hY) zero_le_two

end LogRank.Nimbus
