import PlaneData

noncomputable section
namespace Plane

variable {K T H : Type*} [Field K] [AddCommGroup T] [Module K T]
  [Ring H] [Algebra K H] {A : Table K T H}


structure Mirror (A : Table K T H) where
  u : Slot A
  r : K
  c : K
  nr : r ≠ 0
  nc : c ≠ 0
  value : r * c = 2
  retr : ∀ v, u.d (u.f v) = c • v

variable (m : Mirror A)

def flip : H →ₗ[K] H := LinearMap.id - m.r • (m.u.f.comp m.u.d)

theorem flip_eq (x : H) : flip m x = x - m.r • m.u.f (m.u.d x) := rfl

theorem read_flip (x : H) : m.u.d (flip m x) = -m.u.d x := by
  rw [flip_eq, map_sub, map_smul, m.retr, smul_smul, m.value, two_smul]
  abel

theorem twice (x : H) : flip m (flip m x) = x := by
  rw [flip_eq, read_flip, map_neg, smul_neg, flip_eq]
  abel

theorem reverse_image (v : T) : flip m (m.u.f v) = -m.u.f v := by
  rw [flip_eq, m.retr, map_smul, smul_smul, m.value, two_smul]
  abel

theorem fixed (x : H) : flip m x = x ↔ m.u.d x = 0 := by
  rw [flip_eq]
  constructor
  · intro h
    have e : m.r • m.u.f (m.u.d x) = 0 := by
      calc
        _ = x - (x - m.r • m.u.f (m.u.d x)) := by abel
        _ = _ := by rw [h, sub_self]
    have : m.u.f (m.u.d x) = 0 := by
      simpa only [inv_smul_smul₀ m.nr, smul_zero] using congrArg (fun y => m.r⁻¹ • y) e
    have k := congrArg m.u.d this
    rw [m.retr, map_zero] at k
    simpa only [inv_smul_smul₀ m.nc, smul_zero] using congrArg (fun y => m.c⁻¹ • y) k
  · intro h
    simp [h]

theorem neg_space (h₂ : (2:K) ≠ 0) (x : H) :
    flip m x = -x ↔ x ∈ m.u.f.range := by
  constructor
  · intro h
    rw [flip_eq] at h
    have e : m.r • m.u.f (m.u.d x) = (2:K) • x := by
      rw [two_smul]
      calc
        _ = x - (x - m.r • m.u.f (m.u.d x)) := by abel
        _ = _ := by rw [h, sub_neg_eq_add]
    refine ⟨(2:K)⁻¹ • m.r • m.u.d x, ?_⟩
    rw [map_smul,map_smul,e,inv_smul_smul₀ h₂]
  · rintro ⟨v, rfl⟩
    exact reverse_image m v

end Plane
