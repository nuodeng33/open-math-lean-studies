import RigidityEnd
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
open Module Polynomial Filter
namespace ImageRigidity

variable {K I : Type*} [Field K] {n b : ℕ}

abbrev Vec (K : Type*) (n : ℕ) := Fin n → K
abbrev Sym (K : Type*) (n : ℕ) := Sym2 (Fin n) → K
abbrev Param (K : Type*) [Field K] (n b : ℕ) := Sym K n × End K (Vec K b)

def fill : Sym K n →ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun k := Matrix.of fun i j => k s(i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def left (J : Vec K n ≃ₗ[K] Vec K n) : Sym K n →ₗ[K] End K (Vec K n) :=
  (J.symm.toLinearMap.compRight K).comp (Matrix.toLin'.toLinearMap.comp fill)

theorem read_left (J : Vec K n ≃ₗ[K] Vec K n) (k : Sym K n) :
    LinearMap.toMatrix' (J.toLinearMap.comp (left J k)) = fill k := by
  have he : J.toLinearMap.comp (left J k) = Matrix.toLin' (fill k) := by
    apply LinearMap.ext
    intro v
    exact J.apply_symm_apply (Matrix.toLin' (fill k) v)
  rw [he]
  exact Matrix.toMatrix'_mulVecLin (fill k)

def Asym (J : Vec K n ≃ₗ[K] Vec K n) : Prop :=
  ∃ i j, LinearMap.toMatrix' J.toLinearMap i j ≠ LinearMap.toMatrix' J.toLinearMap j i

theorem scalar_left {J : Vec K n ≃ₗ[K] Vec K n} (hj : Asym J)
    {a : K} {k : Sym K n} (he : left J k = a • LinearMap.id) :
    a = 0 ∧ k = 0 := by
  have h := read_left J k
  rw [he, LinearMap.comp_smul, LinearMap.comp_id, map_smul] at h
  have heq (i j : Fin n) : a * LinearMap.toMatrix' J.toLinearMap i j = k s(i, j) :=
    congrArg (fun M : Matrix _ _ K => M i j) h
  obtain ⟨i,j,hij⟩ := hj
  have hz : a = 0 := by
    by_contra hne
    apply hij
    apply mul_left_cancel₀ hne
    rw [heq i j, heq j i, Sym2.eq_swap (a := i)]
  refine ⟨hz, ?_⟩
  funext p
  induction p using Sym2.inductionOn with
  | mk i j =>
    have hk := heq i j
    rw [hz, zero_mul] at hk
    exact hk.symm

def motion (J : Vec K n ≃ₗ[K] Vec K n) (A : I → Vec K b →ₗ[K] Vec K n) :
    Param K n b →ₗ[K] (I → Vec K b → Vec K n) where
  toFun p x v := left J p.1 (A x v) - A x (p.2 v)
  map_add' := by
    intro p q
    funext x v
    simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, Pi.add_apply]
    exact add_sub_add_comm _ _ _ _
  map_smul' := by
    intro a p
    funext x v
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, Pi.smul_apply,
      RingHom.id_apply, smul_sub]

theorem param_dimension : finrank K (Param K n b) = Nat.choose (n+1) 2 + b*b := by
  rw [finrank_prod, finrank_pi, Sym2.card, Fintype.card_fin, finrank_linearMap,
      finrank_pi, Fintype.card_fin]

variable [IsAlgClosed K] {r : ℕ} {L : Filter I} [L.NeBot]
  {E : I → Submodule K (Vec K n)} {R : Type*} [CommRing R] {C₀ : R[X]}

theorem motion_free [NeZero n] (d : ClassData E L C₀ r)
    {A : I → Vec K b →ₗ[K] Vec K n} {J : Vec K n ≃ₗ[K] Vec K n}
    (hj : Asym J) (ha : ∀ᶠ x in L, (A x).range = E x)
    (hk : ∀ w, (∀ x, A x w = 0) → w = 0) : Function.Injective (motion J A) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  have eqn (x) (w) : left J p.1 (A x w) = A x (p.2 w) :=
    sub_eq_zero.mp (congrFun (congrFun hp x) w)
  obtain ⟨a, h1, h2⟩ := d.slope ha hk eqn
  obtain ⟨hz, he⟩ := scalar_left hj h1
  rw [hz, zero_smul] at h2
  exact Prod.ext he h2

theorem motion_rank [NeZero n] (d : ClassData E L C₀ r)
    {A : I → Vec K b →ₗ[K] Vec K n} {J : Vec K n ≃ₗ[K] Vec K n}
    (hj : Asym J) (ha : ∀ᶠ x in L, (A x).range = E x)
    (hk : ∀ w, (∀ x, A x w = 0) → w = 0) :
    finrank K (motion J A).range = Nat.choose (n+1) 2 + b*b := by
  rw [LinearMap.finrank_range_of_inj (motion_free d hj ha hk), param_dimension]

theorem forty_two {E₀ : I → Submodule K (Vec K 42)}
    (d : ClassData E₀ L C₀ 21)
    {A : I → Vec K 42 →ₗ[K] Vec K 42} {J : Vec K 42 ≃ₗ[K] Vec K 42}
    (hj : Asym J) (ha : ∀ᶠ x in L, (A x).range = E₀ x)
    (hk : ∀ w, (∀ x, A x w = 0) → w = 0) :
    finrank K (motion J A).range = 2667 := by
  rw [motion_rank d hj ha hk]
  decide

theorem twenty_two {E₀ : I → Submodule K (Vec K 42)}
    (d : ClassData E₀ L C₀ 21)
    {A : I → Vec K 22 →ₗ[K] Vec K 42} {J : Vec K 42 ≃ₗ[K] Vec K 42}
    (hj : Asym J) (ha : ∀ᶠ x in L, (A x).range = E₀ x)
    (hk : ∀ w, (∀ x, A x w = 0) → w = 0) :
    finrank K (motion J A).range = 1387 := by
  rw [motion_rank d hj ha hk]
  decide

end ImageRigidity
