import IsoFrameAction

noncomputable section

namespace IsoFrame.Bridge

open Matrix
open IsoMukai (h iota divH)

def SpecialOrthogonal (g : Orth) : Prop :=
  g.det = 1 ∧ ∀ x y : V, (g *ᵥ x) ⬝ᵥ (g *ᵥ y) = x ⬝ᵥ y

private theorem split_action (T : Module.End ℂ W)
    (hf : ∀ z, (T z).1 = z.1) (hl : ∀ a, T (a, 0) = (a, 0)) :
    ∃ g : Orth, T = standardAction g := by
  let t := LinearMap.snd ℂ ℂ V ∘ₗ T ∘ₗ LinearMap.inr ℂ ℂ V
  refine ⟨LinearMap.toMatrix' t, LinearMap.ext ?_⟩
  rintro ⟨a, v⟩
  apply Prod.ext
  · exact hf _
  · change (T (a, v)).2 = t.toMatrix' *ᵥ v
    rw [LinearMap.toMatrix'_mulVec, show (a, v) = (a, 0) + (0, v) by simp,
      map_add, hl, Prod.snd_add, zero_add]
    rfl

variable (s d : ℂ) (hs : s ≠ 0) (hd : d ≠ 0)

include hs hd in
theorem primitive_preimage (v : V) : ∃ x, coords s d x = (0, v) :=
  (coordsEquiv s d hs hd).surjective _

private theorem rotation_block {A : Module.End ℂ LC} (hA : Rotation s d A) :
    ∃ g : Orth, A = rotate s d hs hd g := by
  let e := coordsEquiv s d hs hd
  let T := e.conj A
  have he (x : LC) : T (e x) = e (A x) := by simp [T]
  have hf (z : W) : (T z).1 = z.1 := by
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [he]
    exact rotation_line hA x
  have hh : T (2 * s^2 * d, 0) = (2 * s^2 * d, 0) := by
    rw [← show e (h s d) = (2 * s^2 * d, 0) from coords_h s d, he, hA.2.1]
  have hl (a : ℂ) : T (a, 0) = (a, 0) := by
    have hne : 2 * s^2 * d ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hs)) hd
    have hv : (a, (0 : V)) = (a / (2 * s^2 * d)) • (2 * s^2 * d, (0 : V)) := by
      simp [div_mul_cancel₀ _ hne]
    rw [hv, map_smul, hh]
  obtain ⟨g, hg⟩ := split_action T hf hl
  refine ⟨g, ?_⟩
  change A = e.symm.conj (standardAction g)
  rw [← hg]
  exact (e.conj_symm_conj A).symm

theorem rotation_iff {A : Module.End ℂ LC} :
    Rotation s d A ↔ ∃ g, SpecialOrthogonal g ∧ A = rotate s d hs hd g := by
  constructor
  · intro hA
    obtain ⟨g, rfl⟩ := rotation_block s d hs hd hA
    refine ⟨g, ⟨(rotate_det s d hs hd g).symm.trans hA.1, ?_⟩, rfl⟩
    intro v w
    obtain ⟨x, hx⟩ := primitive_preimage s d hs hd v
    obtain ⟨y, hy⟩ := primitive_preimage s d hs hd w
    have hxy := hA.2.2 x y
    rw [← pair_coords s d hs hd, ← pair_coords s d hs hd x y,
      rotate_coords, rotate_coords, hx, hy] at hxy
    simpa only [IsoInvariant.pair, IsoInvariant.act, one_mul, mul_zero, add_zero] using hxy
  · rintro ⟨g, hg, rfl⟩
    exact rotate_rotation s d hs hd g hg.1 hg.2

theorem compatible_iff_same (g k : Orth) :
    Compatible s d (rotate s d hs hd g) (rotate 1 d one_ne_zero hd k) ↔ g = k := by
  constructor
  · intro h
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨x, hx⟩ := primitive_preimage s d hs hd v
    have hx0 : divH s d x = 0 := congrArg Prod.fst hx
    have eq := congrArg (coords 1 d) (h x hx0)
    rw [rotate_coords, coords_iota s d hs x hx0, coords_iota s d hs _
      ((rotate_line s d hs hd g x).trans hx0), rotate_coords, hx] at eq
    exact congrArg Prod.snd eq.symm
  · rintro rfl
    exact rotate_compatible s d hs hd g

/-- The simultaneous group preserving the two markings and their primitive isometry
is exactly one diagonal copy of the special orthogonal group in these coordinates. -/
theorem simultaneous_iff {A B : Module.End ℂ LC} :
    Rotation s d A ∧ Rotation 1 d B ∧ Compatible s d A B ↔
      ∃ g, SpecialOrthogonal g ∧ A = rotate s d hs hd g ∧
        B = rotate 1 d one_ne_zero hd g := by
  rw [rotation_iff s d hs hd, rotation_iff 1 d one_ne_zero hd]
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, ⟨k, _, rfl⟩, h⟩
    obtain rfl := (compatible_iff_same s d hs hd g k).mp h
    exact ⟨g, hg, rfl, rfl⟩
  · rintro ⟨g, hg, rfl, rfl⟩
    exact ⟨⟨g, hg, rfl⟩, ⟨g, hg, rfl⟩, rotate_compatible s d hs hd g⟩

end IsoFrame.Bridge
