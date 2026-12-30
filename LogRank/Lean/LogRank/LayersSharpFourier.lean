module

public import LogRank.LayersSharpCube

/-! A homogeneous sign product has no high Walsh frequencies.
The linear readout at each column shifts the matching frequency. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Matrix Fork Halo

variable {r d : ℕ} {I J : Type}

private theorem character_prod (x : Fin r → ZMod 2) (h : d < cubeWeight x)
    (w : Fin d → Option (Fin r)) :
    ∑ g, walshChar x g * (∏ j, Paths.signed (cubeTable r) g (w j)) = 0 := by
  induction d generalizing x with
  | zero =>
    have hx : x ≠ 0 := by
      intro he
      simp [he,cubeWeight] at h
    simp only [Finset.univ_eq_empty,prod_empty,mul_one]
    rw [walshChar_sum,ite_eq_right hx]
  | succ d ih =>
    have hh := weight_down x (w 0)
    refine Eq.trans ?_ (ih (x + cubeAxis r (w 0)) (by omega) fun i => w i.succ)
    apply sum_congr rfl
    intro g _
    rw [Fin.prod_univ_succ,← mul_assoc,cube_sign]

theorem character_degree (x : Fin r → ZMod 2) (h : d < cubeWeight x)
    {v : (Fin r → ZMod 2) → ℝ} (hv : v ∈ degree (cubeTable r) d) :
    walshChar x ⬝ᵥ v = 0 := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b,rfl⟩ := hw
    exact character_prod x h b
  | zero => exact dotProduct_zero _
  | add a b _ _ ha hb => rw [dotProduct_add,ha,hb,add_zero]
  | smul c a _ ha => rw [dotProduct_smul,ha,smul_zero]

theorem cube_support (W : Matrix (Fin r → ZMod 2) J ℝ)
    (hw : ∀ j, W.col j ∈ degree (cubeTable r) d)
    (x : Fin r → ZMod 2) (h : d < cubeWeight x) :
    fourier (walsh r) W x = 0 := by
  funext j
  change (Fintype.card (Fin r → ZMod 2) : ℝ)⁻¹ * (walshChar x ⬝ᵥ W.col j) = 0
  rw [character_degree x h (hw j),mul_zero]

theorem cube_shift [Fintype I] (V : Matrix (Fin r → ZMod 2) I ℝ)
    (W : Matrix (Fin r → ZMod 2) J ℝ) (T : Matrix J I ℝ)
    (y : Option (Fin r)) (he : ∀ g, T *ᵥ V g = Paths.signed (cubeTable r) g y • W g)
    (x : Fin r → ZMod 2) :
    T *ᵥ fourier (walsh r) V (x + cubeAxis r y) = fourier (walsh r) W x := by
  funext k
  calc
    _ = (Fintype.card (Fin r → ZMod 2) : ℝ)⁻¹ *
        ∑ g, walshChar (x + cubeAxis r y) g * (T *ᵥ V g) k := by
      simp only [fourier,mulVec,dotProduct,Finset.mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro g _
      apply sum_congr rfl
      intro i _
      change T k i * (_ * (walshChar (x + cubeAxis r y) g * V g i)) = _
      ring
    _ = _ := by
      change _ = (Fintype.card (Fin r → ZMod 2) : ℝ)⁻¹ * ∑ g, walshChar x g * W g k
      congr 1
      apply sum_congr rfl
      intro g _
      rw [he,Pi.smul_apply,smul_eq_mul,cube_sign,mul_assoc,
        ← mul_assoc (Paths.signed (cubeTable r) g y),← sq,Angle.sign_square,one_mul]

end LogRank.Layers
