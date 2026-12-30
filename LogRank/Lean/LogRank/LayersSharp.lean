module

public import LogRank.LayersSharpFourier
public import LogRank.LayersShadow
public import LogRank.HaloNormalize

/-! The coordinate table with its constant sign column forces the
cumulative binomial ratio, even for nonuniform marker lengths. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Matrix Fork Halo

variable {r d : ℕ} {a : ℝ}
  {E O : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ}

theorem cube_trace (h : Halo.Joint (cubeTable r) E O)
    (ho : ∀ j, O.col j ∈ degree (cubeTable r) d) :
    (∑ i, O i i) * (volume r (d+1) : ℝ) ≤ (∑ i, E i i) * (volume r d : ℝ) := by
  obtain ⟨V,W,T,hV,hW,hc,ht⟩ := h.raw
  have hw := inherit_col W (degree (cubeTable r) d) (by rw [hW]; exact ho)
  let u := fun x => fourier (walsh r) W x ⬝ᵥ fourier (walsh r) W x
  let z := fun x => fourier (walsh r) V x ⬝ᵥ fourier (walsh r) V x
  have hd (x) (hx : d < cubeWeight x) : u x = 0 := by
    unfold u
    rw [cube_support W hw x hx,zero_dotProduct]
  have hs (x) (y : Option (Fin r)) : u x ≤ z (x + cubeAxis r y) := by
    have hh := hc y (fourier (walsh r) V (x + cubeAxis r y))
    rw [cube_shift V W (T y) y (ht y) x] at hh
    exact hh
  have he := weighted_shadow u z (fun _ => Angle.nn _) (fun _ => Angle.nn _) hd
    (fun x => by simpa only [cubeAxis,add_zero] using hs x none)
    (fun x j => hs x (some j))
  let c := (Fintype.card (Fin r → ZMod 2) : ℝ)⁻¹
  have hu : ∑ x, u x = c * ∑ i, O i i := by
    rw [← hW]
    exact parseval (walsh r) W
  have hz : ∑ x, z x = c * ∑ i, E i i := by
    rw [← hV]
    exact parseval (walsh r) V
  rw [hu,hz,mul_assoc,mul_assoc] at he
  exact le_of_mul_le_mul_left he (show 0 < c by unfold c; positivity)

theorem cube_lower (h : Halo.Joint (cubeTable r) E O)
    (ho : ∀ j, O.col j ∈ degree (cubeTable r) d)
    (he : ∀ i, E i i ≤ a * O i i) (hp : ∃ i, 0 < O i i) :
    (volume r (d+1) : ℝ) ≤ a * volume r d := by
  obtain ⟨i,hi⟩ := hp
  have hpos : 0 < ∑ j, O j j := by
    apply lt_of_lt_of_le hi
    exact single_le_sum (f := fun j => O j j)
      (fun _ _ => h.right.diag_nonneg) (mem_univ i)
  apply le_of_mul_le_mul_left _ hpos
  have hh := sum_le_sum (s := univ) (fun i _ => he i)
  rw [← Finset.mul_sum] at hh
  apply (cube_trace h ho).trans
  rw [← mul_assoc,mul_comm (∑ j, O j j) a]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

end LogRank.Layers
