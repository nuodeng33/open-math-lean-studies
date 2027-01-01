import GateBudget
namespace Gate
open Module
variable {K L V : Type*} [Field K] [AddCommGroup L] [Module K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K L]


noncomputable def width (R : L →ₗ[K] V) : ℕ := finrank K R.range

theorem widthZero (R : L →ₗ[K] V) :
    width R = 0 ↔ R = 0 :=
  Submodule.finrank_eq_zero.trans LinearMap.range_eq_bot

theorem widthAdd (R S : L →ₗ[K] V) :
    width (R+S) ≤ width R + width S := by
  have h := Submodule.finrank_mono (LinearMap.range_add_le R S)
  have k := Submodule.finrank_sup_add_finrank_inf_eq R.range S.range
  unfold width
  omega

omit [FiniteDimensional K L] in
theorem lineWidth (f : L →ₗ[K] K) (v : V) :
    width (f.smulRight v) ≤ 1 := by
  let g := LinearMap.smulRight (LinearMap.id (R := K) (M := K)) v
  have h : (f.smulRight v).range ≤ g.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  have := (Submodule.finrank_mono h).trans g.finrank_range_le
  rwa [finrank_self] at this

theorem reduce (R : L →ₗ[K] V) (t : L) (φ : V →ₗ[K] K)
    (ht : φ (R t) = 1) :
    width (R - (φ.comp R).smulRight (R t)) + 1 = width R := by
  let g := (φ.comp R).smulRight (R t)
  have le : (R-g).range ≤ R.range := by
    rintro _ ⟨x,rfl⟩
    refine ⟨x - φ (R x) • t,?_⟩
    rw [map_sub,map_smul]
    rfl
  have gt : ¬ R.range ≤ (R-g).range := by
    intro h
    obtain ⟨x,hx⟩ := h (show R t ∈ R.range from ⟨t,rfl⟩)
    apply_fun φ at hx
    simp only [g,LinearMap.sub_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,
      map_sub,map_smul,ht,smul_eq_mul,mul_one,sub_self] at hx
    exact zero_ne_one hx
  have lo := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le gt)
  have he : width (R-g) < width R := lo
  have hi := widthAdd (R-g) g
  rw [sub_add_cancel] at hi
  have hone : width g ≤ 1 := lineWidth _ _
  change width (R-g)+1=width R
  omega


def levelCut (R : L →ₗ[K] V) (A : Submodule K L) (B : Submodule K V) :=
  B.mkQ.comp (R.domRestrict A)

noncomputable def loss (R : L →ₗ[K] V) (A : Submodule K L) (B : Submodule K V) :=
  width (levelCut R A B)

theorem lossZero (R : L →ₗ[K] V) (A : Submodule K L) (B : Submodule K V) :
    loss R A B = 0 ↔ ∀ x ∈ A, R x ∈ B := by
  rw [loss,widthZero]
  constructor
  · intro h x hx
    have k := DFunLike.congr_fun h (⟨x,hx⟩ : A)
    exact (Submodule.Quotient.mk_eq_zero B).mp k
  intro h
  apply LinearMap.ext
  intro x
  exact (Submodule.Quotient.mk_eq_zero B).mpr (h x x.property)

theorem lossAntitone (R : L →ₗ[K] V) (A : Submodule K L) {B C : Submodule K V}
    (h : B ≤ C) : loss R A C ≤ loss R A B := by
  have h' : B ≤ C.mkQ.ker := by rwa [Submodule.ker_mkQ]
  let k := B.liftQ C.mkQ h'
  have eq : levelCut R A C = k.comp (levelCut R A B) := rfl
  unfold loss width
  rw [eq,LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem lossReduce (R : L →ₗ[K] V) (A : Submodule K L) (B : Submodule K V)
    (t : L) (φ : V →ₗ[K] K) (ht : φ (R t) = 1) (hA : t ∈ A)
    (hB : B ≤ φ.ker) :
    loss (R - (φ.comp R).smulRight (R t)) A B + 1 = loss R A B := by
  let ψ := B.liftQ φ hB
  let u : A := ⟨t,hA⟩
  let M := levelCut R A B
  have eq : levelCut (R - (φ.comp R).smulRight (R t)) A B =
      M - (ψ.comp M).smulRight (M u) := by
    apply LinearMap.ext
    intro x
    change B.mkQ (R x - φ (R x) • R t) = B.mkQ (R x) - φ (R x) • B.mkQ (R t)
    rw [map_sub,map_smul]
  unfold loss
  rw [eq]
  exact reduce M u ψ ht

end Gate
