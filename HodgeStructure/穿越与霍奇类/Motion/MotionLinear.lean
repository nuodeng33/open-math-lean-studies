import MotionFirst

noncomputable section
namespace PeriodMotion
open Matrix
variable {ι κ U F : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [Field F] [NeZero (2:F)] [AddCommGroup U] [Module F U]
variable {J : Matrix ι ι F} {K : Matrix κ κ F} {T : Matrix κ ι F}
variable {B : U →ₗ[F] Matrix ι κ F} {g : U →ₗ[F] U →ₗ[F] F} {u : U}

def lhs (J : Matrix ι ι F) (B : U →ₗ[F] Matrix ι κ F) :
    Matrix κ ι F →ₗ[F] Matrix ι κ F × (U → Matrix κ κ F) where
  toFun T := (J*Tᵀ,fun v => cross T (B v))
  map_add' T S := by
    apply Prod.ext
    · simp only [Prod.fst_add,transpose_add,Matrix.mul_add]
    · funext v
      simp only [Prod.snd_add,Pi.add_apply,cross,transpose_add,Matrix.mul_add,Matrix.add_mul]
      abel
  map_smul' c T := by
    apply Prod.ext
    · simp only [Prod.smul_fst,RingHom.id_apply,transpose_smul,Matrix.mul_smul]
    · funext v
      simp only [Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,cross,transpose_smul,
        Matrix.mul_smul,Matrix.smul_mul,smul_sub]

def rhs (K : Matrix κ κ F) (B : U →ₗ[F] Matrix ι κ F) (g : U →ₗ[F] U →ₗ[F] F) :
    U →ₗ[F] Matrix ι κ F × (U → Matrix κ κ F) where
  toFun u := (B u,fun v => g u v • K)
  map_add' u v := by
    apply Prod.ext
    · simp
    · funext w
      simp [add_smul]
  map_smul' c u := by
    apply Prod.ext
    · simp
    · funext v
      simp [SemigroupAction.mul_smul]

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] [NeZero (2:F)] in
theorem first_iff : first J K B g u T ↔ lhs J B T = rhs K B g u := by
  simp only [first,lhs,rhs,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk.injEq,
    funext_iff]

omit [NeZero (2:F)] in
theorem simultaneous {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (f : V →ₗ[F] W) (l : U →ₗ[F] W) (h : ∀ u, ∃ v, f v = l u) :
    ∃ m : U →ₗ[F] V, ∀ u, f (m u) = l u := by
  obtain ⟨r,hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let z := l.codRestrict (LinearMap.range f) h
  refine ⟨r.comp z,?_⟩
  intro u
  exact congrArg Subtype.val (LinearMap.congr_fun hr (z u))

theorem allDirections (hJ : Jᵀ = -J) :
    (∀ u : U, ∃ T : Matrix κ ι F, first J K B g u T) ↔
      ∃ t : U →ₗ[F] Matrix κ ι F, ∀ u, full J K B g u (t u) := by
  constructor
  · intro h
    simp only [first_iff] at h
    obtain ⟨t,ht⟩ := simultaneous (lhs J B) (rhs K B g) h
    exact ⟨t,fun u => (exact_iff hJ).mpr (first_iff.mpr (ht u))⟩
  · rintro ⟨t,ht⟩ u
    exact ⟨_,(exact_iff hJ).mp (ht u)⟩

end PeriodMotion
