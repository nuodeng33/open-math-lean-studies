import IsoFramePrimitiveC
import IsoInvariantForms
import IsoMukai
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace IsoFrame.Bridge

abbrev L := IsoMukai.H ℤ Marked.R
abbrev LC := IsoMukai.H ℂ RC

def castH (x : L) : LC := (x.1, x.2.1, fun i => x.2.2 i)

/-- The line component records intersection with the polarization. The difference
coordinate is divided by s to identify the two primitive lines. -/
def project (s d : ℂ) (x : LC) : ℂ × P :=
  (IsoMukai.divH s d x, (x.1 * s^2 * d - x.2.1) / s, x.2.2)

def recombine (s d : ℂ) (z : ℂ × P) : LC :=
  ((z.1 + s * z.2.1) / (2 * s^2 * d), (z.1 - s * z.2.1) / 2, z.2.2)

def projectEquiv (s d : ℂ) (hs : s ≠ 0) (hd : d ≠ 0) : LC ≃ₗ[ℂ] ℂ × P where
  toFun := project s d
  invFun := recombine s d
  left_inv x := by
    simp only [project, recombine, IsoMukai.divH, Prod.ext_iff]
    exact ⟨by field_simp; ring, by field_simp; ring, trivial⟩
  right_inv z := by
    simp only [project, recombine, IsoMukai.divH, Prod.ext_iff]
    exact ⟨by field_simp; ring, by field_simp; ring, trivial⟩
  map_add' x y := by
    simp only [project, IsoMukai.divH, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    exact ⟨by ring, by ring, trivial⟩
  map_smul' c x := by
    simp only [project, IsoMukai.divH, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd,
      RingHom.id_apply, smul_eq_mul]
    exact ⟨by ring, by ring, trivial⟩

def coords (s d : ℂ) (x : LC) : IsoInvariant.X ℂ :=
  ((project s d x).1, standard d (project s d x).2)

def coordsEquiv (s d : ℂ) (hs : s ≠ 0) (hd : d ≠ 0) : LC ≃ₗ[ℂ] IsoInvariant.X ℂ :=
  (projectEquiv s d hs hd).trans ((LinearEquiv.refl ℂ ℂ).prodCongr (standard d))

theorem coordsEquiv_apply (s d : ℂ) (hs : s ≠ 0) (hd : d ≠ 0) (x : LC) :
    coordsEquiv s d hs hd x = coords s d x := rfl

def X (s d : ℤ) (x : L) : IsoInvariant.X ℂ := coords s d (castH x)
def Y (d : ℤ) (x : L) : IsoInvariant.X ℂ := X 1 d x

theorem X_fst (s d : ℤ) (x : L) : (X s d x).1 = ↑(IsoMukai.divH s d x) := by
  simp [X, coords, project, castH, IsoMukai.divH]

theorem Y_fst (d : ℤ) (x : L) : (Y d x).1 = ↑(IsoMukai.divH 1 d x) :=
  X_fst 1 d x

theorem pair_coords (s d : ℂ) (hs : s ≠ 0) (hd : d ≠ 0) (x y : LC) :
    IsoInvariant.pair 1 (1 / (2 * s^2 * d)) (coords s d x) (coords s d y) =
      IsoMukai.pair pairC x y := by
  simp only [IsoInvariant.pair, coords, standard_dot d hd, primitive_apply, project,
    IsoMukai.divH, IsoMukai.pair]
  field_simp
  ring

theorem phi_coords (s d : ℂ) (hs : s ≠ 0) (hd : d ≠ 0) (x z : LC) :
    IsoInvariant.pair s (1 / (2 * d)) (coords s d x) (coords 1 d z) =
      x.2.1 * z.1 + s^2 * x.1 * z.2.1 + s * pairC x.2.2 z.2.2 := by
  simp only [IsoInvariant.pair, coords, standard_dot d hd, primitive_apply, project, IsoMukai.divH]
  field_simp
  ring

theorem pair_XX (s d : ℤ) (hs : s ≠ 0) (hd : d ≠ 0) (x y : L) :
    IsoInvariant.pair 1 (1 / (2 * (s : ℂ)^2 * d)) (X s d x) (X s d y) =
      ↑(IsoMukai.pair Marked.pair x y) := by
  rw [X, X, pair_coords _ _ (by exact_mod_cast hs) (by exact_mod_cast hd)]
  simp only [IsoMukai.pair, castH, pairC_cast, Int.cast_add, Int.cast_mul]

theorem phi_XY (s d : ℤ) (hs : s ≠ 0) (hd : d ≠ 0) (x z : L) :
    IsoInvariant.pair (s : ℂ) (1 / (2 * (d : ℂ))) (X s d x) (Y d z) =
      ↑(IsoMukai.phi Marked.pair s x z) := by
  rw [Y, X, X, Int.cast_one, phi_coords _ _ (by exact_mod_cast hs) (by exact_mod_cast hd)]
  simp only [IsoMukai.phi_apply, castH, pairC_cast, Int.cast_add, Int.cast_mul, Int.cast_pow]

theorem phi_YX (s d : ℤ) (hs : s ≠ 0) (hd : d ≠ 0) (x z : L) :
    IsoInvariant.pair (s : ℂ) (1 / (2 * (d : ℂ))) (Y d z) (X s d x) =
      ↑(IsoMukai.phi Marked.pair s x z) := by
  rw [IsoInvariant.pair_comm, phi_XY s d hs hd]

end IsoFrame.Bridge
