import IsoMukaiCycle

namespace IsoMukai

section Character

variable {R : Type*} [AddCommGroup R] [Module ℤ R]
  (B : R →ₗ[ℤ] R →ₗ[ℤ] ℤ)

/-- Inverse of multiplication by √td. -/
def untodd : M ℤ R →ₗ[ℤ] M ℤ R where
  toFun x := (x.1, x.2.1 - x.1, x.2.2)
  map_add' _ _ := by simp; ring
  map_smul' c x := by simp [mul_sub]

omit [Module ℤ R] in
theorem untodd_td (x : M ℤ R) : untodd (td x) = x := by
  simp [untodd,td]

omit [Module ℤ R] in
theorem td_untodd (x : M ℤ R) : td (untodd x) = x := by
  simp [untodd,td]

def integralTop : LinearMap.BilinForm ℤ (M ℤ R) :=
  LinearMap.mk₂ ℤ (top B)
    (by intros; simp [top,cup,pair]; ring)
    (by intros; simp [top,cup,pair]; ring)
    (by intros; simp [top,cup,pair]; ring)
    (by intros; simp [top,cup,pair]; ring)

def gAdd (s d : ℤ) (j : Bool) : M ℤ R →+ M ℤ R where
  toFun x := g s d j x
  map_zero' := by cases j <;> simp [g_apply, act, orient, Prod.ext_iff]
  map_add' x y := by
    cases j <;> simp [act,orient,g_apply,Prod.ext_iff] <;> constructor <;>
      first | ring1 | constructor <;> ring

/-- The integral topological candidate. It depends on the marked lattice
alone. An algebraic complex realizing this candidate requires separate input. -/
def candidate (s d : ℤ) (j : Bool) : LinearMap.BilinForm ℤ (M ℤ R) :=
  (integralTop B).compl₁₂ ((gAdd s d j).toIntLinearMap.comp untodd) untodd

def rationalize (C : LinearMap.BilinForm ℤ (M ℤ R)) : Kernel R :=
  LinearMap.mk₂ ℤ (fun x y => (C x y : ℚ))
    (by intros; simp)
    (by intros; simp [zsmul_eq_mul])
    (by intros; simp)
    (by intros; simp [zsmul_eq_mul])

theorem candidate_apply (s d : ℤ) (j : Bool) (x y : M ℤ R) :
    candidate B s d j x y = top B (g s d j (untodd x)) (untodd y) := rfl

theorem induces_iff (s d : ℤ) (j : Bool) (P : Kernel R) :
    Induces B s d j P ↔ P = rationalize (candidate B s d j) := by
  constructor
  · intro hP
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have e := hP (untodd x) (untodd y)
    rwa [cup_sqrtTodd, cup_sqrtTodd, td_untodd, td_untodd] at e
  · rintro rfl x y
    rw [cup_sqrtTodd, cup_sqrtTodd]
    change ((candidate B s d j (td x) (td y) : ℤ) : ℚ) = _
    rw [candidate_apply, untodd_td, untodd_td]

theorem unique_character (s d : ℤ) (j : Bool) : ∃! P, Induces B s d j P := by
  refine ⟨rationalize (candidate B s d j), (induces_iff B s d j _).mpr rfl, ?_⟩
  intro P hP
  exact (induces_iff B s d j P).mp hP

theorem integral_character {s d : ℤ} {j : Bool} {P : Kernel R}
    (hP : Induces B s d j P) (x y : M ℤ R) : Cross.integ (P x y) := by
  rw [(induces_iff B s d j _).mp hP]
  exact ⟨candidate B s d j x y,rfl⟩

end Character

end IsoMukai
