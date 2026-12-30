import IsoInvariantSO

/-! Reduction of special orthogonal invariance to products of two reflections. -/
namespace IsoInvariant

open Matrix

variable {K I : Type*} [Field K]

def rho (u : V K) : Matrix Axis Axis K := mirror u (-2 / (u ⬝ᵥ u))

def orthogonal (g : Matrix Axis Axis K) : Prop :=
  ∀ x y : V K, (g *ᵥ x) ⬝ᵥ (g *ᵥ y) = x ⬝ᵥ y

theorem rho_det {u : V K} (hu : u ⬝ᵥ u ≠ 0) : (rho u).det = -1 :=
  mirror_det (div_mul_cancel₀ _ hu)

theorem rho_orthogonal {u : V K} (hu : u ⬝ᵥ u ≠ 0) : orthogonal (rho u) :=
  mirror_dot (div_mul_cancel₀ _ hu)

theorem rho_fix {u x : V K} (h : u ⬝ᵥ x = 0) : rho u *ᵥ x = x := by
  rw [rho, mirror_apply, h, mul_zero, zero_smul, add_zero]

theorem rho_neg {u : V K} (hu : u ⬝ᵥ u ≠ 0) : rho u *ᵥ u = -u := by
  rw [rho, mirror_apply, div_mul_cancel₀ _ hu]
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem rho_involutive {u : V K} (hu : u ⬝ᵥ u ≠ 0) (x : V K) :
    rho u *ᵥ (rho u *ᵥ x) = x := by
  have hx : u ⬝ᵥ (rho u *ᵥ x) = -(u ⬝ᵥ x) := by
    have h := rho_orthogonal hu u x
    rw [rho_neg hu, neg_dotProduct] at h
    simpa using congrArg Neg.neg h
  rw [show rho u *ᵥ (rho u *ᵥ x) =
      (rho u *ᵥ x) + (-2 / (u ⬝ᵥ u) * (u ⬝ᵥ (rho u *ᵥ x))) • u from
    mirror_apply _ _ _, hx, rho, mirror_apply, mul_neg, neg_smul, add_neg_cancel_right]

theorem rho_diff {x y : V K} (h : x ⬝ᵥ x = y ⬝ᵥ y) (hne : (x-y) ⬝ᵥ (x-y) ≠ 0) :
    rho (x-y) *ᵥ x = y := by
  have hc : -2 / ((x-y) ⬝ᵥ (x-y)) * ((x-y) ⬝ᵥ x) = (-1 : K) := by
    rw [div_mul_eq_mul_div, div_eq_iff hne, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      dotProduct_comm y x, h]
    ring
  rw [rho, mirror_apply, hc, neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel]

theorem act_mul (g h : Matrix Axis Axis K) (x : X K) :
    act (g * h) x = act g (act h x) := by
  simp only [act, mulVec_mulVec]

theorem act_involutive {u : V K} (hu : u ⬝ᵥ u ≠ 0) (x : X K) :
    act (rho u) (act (rho u) x) = x := by
  simp only [act, rho_involutive hu]

theorem orthogonal.mul {g h : Matrix Axis Axis K} (hg : orthogonal g)
    (hh : orthogonal h) : orthogonal (g * h) := by
  intro x y
  rw [← mulVec_mulVec, ← mulVec_mulVec, hg, hh]

def DoubleFixed (F : Form K I) : Prop :=
  ∀ u v : V K, u ⬝ᵥ u ≠ 0 → v ⬝ᵥ v ≠ 0 →
    ∀ z : I → X K, F (fun i => act (rho u) (act (rho v) (z i))) = F z

private def Good (F : Form K I) (g : Matrix Axis Axis K) : Prop :=
  (g.det = 1 → ∀ z : I → X K, F (fun i => act g (z i)) = F z) ∧
  (g.det = -1 → ∀ v : V K, v ⬝ᵥ v ≠ 0 → ∀ z : I → X K,
    F (fun i => act (rho v) (act g (z i))) = F z)

private theorem good_step {F : Form K I} (h : DoubleFixed F)
    {g : Matrix Axis Axis K} (u : V K) (hu : u ⬝ᵥ u ≠ 0)
    (hh : Good F (rho u * g)) : Good F g := by
  constructor
  · intro hd z
    have ht := hh.2 (by rw [det_mul, rho_det hu, hd, mul_one]) u hu z
    simpa only [act_mul, act_involutive hu] using ht
  intro hd v hv z
  have ht := hh.1 (by rw [det_mul, rho_det hu, hd, neg_mul_neg, one_mul]) z
  have hp := h v u hv hu (fun i => act (rho u * g) (z i))
  simpa only [act_mul, act_involutive hu] using hp.trans ht

variable [CharZero K]

private theorem good_induct {F : Form K I} (h : DoubleFixed F) (s : Finset Axis)
    {g : Matrix Axis Axis K} (hg : orthogonal g)
    (hf : ∀ j, j ∉ s → g *ᵥ unitVec K j = unitVec K j) : Good F g := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    have he : g = 1 := by
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [one_mulVec]
      exact hf i (by simp)
    subst g
    constructor
    · intro _ z
      simp [act]
    intro hd
    norm_num at hd
  | @insert a s _ ih =>
    let y := unitVec K a
    let x := g *ᵥ y
    have hy : y ⬝ᵥ y = 1 := by simp [y, unit_dot]
    have hx : x ⬝ᵥ x = y ⬝ᵥ y := hg y y
    have he (j : Axis) (hja : j ≠ a) (hj : j ∉ s) :
        g *ᵥ unitVec K j = unitVec K j ∧ x ⬝ᵥ unitVec K j = 0 ∧ y ⬝ᵥ unitVec K j = 0 := by
      have hh := hf j (by simp [hja, hj])
      have hyj : y ⬝ᵥ unitVec K j = 0 := by simp [y, unit_dot, hja.symm]
      have hxj := hg y (unitVec K j)
      rw [hh, hyj] at hxj
      exact ⟨hh, hxj, hyj⟩
    by_cases hne : (x-y) ⬝ᵥ (x-y) = 0
    · have hu : (x - -y) ⬝ᵥ (x - -y) ≠ 0 := by
        have hid : (x - -y) ⬝ᵥ (x - -y) = 4 - (x-y) ⬝ᵥ (x-y) := by
          simp only [sub_neg_eq_add, add_dotProduct, dotProduct_add, sub_dotProduct,
            dotProduct_sub, hx, hy]
          ring
        rw [hid, hne]
        norm_num
      have hv : y ⬝ᵥ y ≠ 0 := by rw [hy]; exact one_ne_zero
      apply good_step h (x - -y) hu
      apply good_step h y hv
      apply ih ((rho_orthogonal hv).mul ((rho_orthogonal hu).mul hg))
      intro j hj
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      by_cases hja : j = a
      · subst j
        change rho y *ᵥ (rho (x - -y) *ᵥ x) = y
        rw [rho_diff (by rwa [neg_dotProduct_neg]) hu, mulVec_neg, rho_neg hv, neg_neg]
      obtain ⟨hjg, hxj, hyj⟩ := he j hja hj
      rw [hjg, rho_fix (u := x - -y) (by rw [sub_dotProduct, neg_dotProduct, hxj, hyj]; simp),
        rho_fix hyj]
    apply good_step h (x-y) hne
    apply ih ((rho_orthogonal hne).mul hg)
    intro j hj
    rw [← mulVec_mulVec]
    by_cases hja : j = a
    · subst j
      exact rho_diff hx hne
    obtain ⟨hjg, hxj, hyj⟩ := he j hja hj
    rw [hjg, rho_fix (by rw [sub_dotProduct, hxj, hyj, sub_zero])]

theorem DoubleFixed.soFixed {F : Form K I} (h : DoubleFixed F) : SOFixed F := by
  intro g hd hg
  exact (good_induct h Finset.univ (g := g) hg (by simp)).1 hd

end IsoInvariant
