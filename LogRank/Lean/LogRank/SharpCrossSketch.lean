module

public import LogRank.SharpCrossRoom

/-! The initial sketch depends on the coefficient bound and projected
rank alone. The separate independent-pair estimate enters at later scales. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet.SharpCross

open Finset Matrix Moment Compression Real

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y} {n a r e : ℕ} {t : ℝ}

namespace Witness
variable (C : Witness Q n t V)

def code (g : ℕ) (i : V) : Slots (L × Z) (H × Z) g → ℝ :=
  pair (mono (pair (C.w i) (C.c i)) g) (mono (pair (C.v i) (C.c i)) g)

theorem code_apply (g : ℕ) (i : V) :
    jointShape Q g *ᵥ C.code g i = sideBySide C.v C.w g i := by
  have hk (A : Matrix (Fin g → H) (Fin g → L × Z) ℝ)
      (D : Matrix (Fin g → L) (Fin g → H × Z) ℝ) (u : (Fin g → L × Z) → ℝ)
      (v : (Fin g → H × Z) → ℝ) :
      kronecker A D *ᵥ pair u v = pair (A *ᵥ u) (D *ᵥ v) := apply_pair A D u v
  rw [jointShape,code,hk,matrixPower_apply,matrixPower_apply,
    leftShape_read (C.lift i),rightShape_read (C.lift i),C.apply_left,C.apply_right]
  rfl

theorem code_energy (g : ℕ) (i : V) : en (C.code g i) ≤ ((n:ℝ)^4)^g := by
  have he : en (C.c i) ≤ (n:ℝ)^2 := C.budget i
  rw [code,en_pair,en_mono,en_mono,en_pair,en_pair,
    show en (C.w i) = 1 from C.right i,show en (C.v i) = 1 from C.left i,
    one_mul,← mul_pow]
  exact pow_le_pow_left₀ (mul_self_nonneg _)
    ((mul_self_le_mul_self (en_nn _) he).trans_eq (by ring)) _

include C in
theorem mass_pos (i : V) : 0 < Angle.mass Q := by
  have hh := times_en (leftShape Q) (pair (C.w i) (C.c i))
  rw [leftShape_read (C.lift i),C.apply_left,show en (C.v i) = 1 from C.left i,
    leftShape_mass] at hh
  exact pos_of_mul_pos_left (zero_lt_one.trans_le hh) (en_nn _)

theorem sketch (hn : 0 < n) (hr : Angle.mass Q ≤ r) (g : ℕ) :
    Sketch (sideBySide C.v C.w g) (rankPrice r n ^ g) (1/2^g) := by
  have hm : Angle.mass (jointShape Q g) ≤ ((r:ℝ)^2)^g := by
    rw [jointShape_mass]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (Angle.mass_nn Q) hr 2) _
  have hh := generated_sketch _ _ _ hm (C.code_energy g)
    (by positivity : 0 < ((2 * (n:ℝ)^4)^g)⁻¹) (C.code_apply g)
  have hd : ((r:ℝ)^2)^g / ((2 * (n:ℝ)^4)^g)⁻¹ = rankPrice r n ^ g := by
    rw [div_inv_eq_mul,← mul_pow,rankPrice]
    congr 1
    ring
  have he : ((2 * (n:ℝ)^4)^g)⁻¹ * ((n:ℝ)^4)^g = 1/2^g := by
    rw [mul_pow]
    field_simp
  rwa [hd,he] at hh

end Witness

theorem impossible {k : ℕ} (ht : 16 ≤ t) (he : (n:ℝ) = t^64) (hn : 0 < n)
    (hk : 0 < k) (hs : 5*k+3 ≤ 16*n^2) (hd : rankPrice r n ^ 256 ≤ t^(9*k))
    (hu : (2:ℝ)^k ≤ t^32) (hV : V.Nonempty) (hQ : Contractive Q) (hm : Angle.mass Q ≤ r)
    (C : Witness Q n t V) : False := by
  have : Nonempty V := hV.coe_sort
  have hr : (0:ℝ) < r := (C.mass_pos (Classical.choice hV.coe_sort)).trans_le hm
  have hinit := C.sketch hn hm (256*(16*n^2))
  have hsize : 16*n^2 ≤ 256*(16*n^2) := Nat.le_mul_of_pos_left _ (by decide)
  have hi := hinit.enlarge
    (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^(16*n^2))
      (pow_le_pow_right₀ (by norm_num) hsize))
  obtain ⟨j,hj,hbad⟩ := missing_of_sketch (v := C.v) (w := C.w) C.left C.right
    (by linarith only [ht]) hk hs (by unfold rankPrice; positivity) hi hd
  apply hbad
  rw [replication,Nat.mul_assoc]
  exact detector_stage C hQ ht he hn (Nat.le_mul_of_pos_right _ (by positivity))
    (range_bound he hu hj)

end LogRank.Jet.SharpCross
