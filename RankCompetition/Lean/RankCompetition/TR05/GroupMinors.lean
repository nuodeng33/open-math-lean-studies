module

public import StructureCompetition.RealProjection.Coordinates
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic

/-!
Intersect finitely many full-rank tests. Different tests may be witnessed
at different configurations. A fixed left inverse at a single point
gives a minor on the whole parameter space via its determinant.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group

variable {X D V : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup D] [Module ℝ D] [AddCommGroup V] [Module ℝ V]

theorem poly_product {ι : Type*} (s : Finset ι) {z : ι → X → ℝ}
    (h : ∀ i ∈ s, IsPoly (z i)) : IsPoly (fun x => ∏ i ∈ s, z i x) := by
  induction s using Finset.induction with
  | empty => simp only [prod_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem poly_pi {ι : Type*} [Fintype ι] {f : X → ι → ℝ}
    (h : ∀ i, IsPoly (fun x => f x i)) : PMap f := by
  have he (x) : f x = ∑ i, f x i • Pi.single i 1 := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  have he' : f = fun x => ∑ i, f x i • Pi.single i 1 := funext he
  rw [he']
  exact PMap.sum _ (z:=fun i x => f x i • Pi.single i (1:ℝ))
    fun i _ => PMap.smul (h i) (PMap.const _)

def General (P : X → Prop) : Prop :=
  ∃ f : X → ℝ, IsPoly f ∧ (∃ x, f x ≠ 0) ∧ ∀ x, f x ≠ 0 → P x

variable [FiniteDimensional ℝ X]

theorem both {f g : X → ℝ} (hf : IsPoly f) (hg : IsPoly g)
    (hx : ∃ x, f x ≠ 0) (hy : ∃ y, g y ≠ 0) : ∃ x, f x * g x ≠ 0 := by
  let b := finBasis ℝ X
  obtain ⟨p,hp⟩ := (coordinate_iff b f).mp hf
  obtain ⟨q,hq⟩ := (coordinate_iff b g).mp hg
  by_contra! he
  have hz : p*q = 0 := by
    apply MvPolynomial.funext
    intro z
    obtain ⟨x,rfl⟩ := b.equivFun.surjective z
    rw [map_mul,map_zero]
    exact (congrArg₂ (· * ·) (hp x).symm (hq x).symm).trans (he x)
  rcases mul_eq_zero.mp hz with h|h
  · obtain ⟨x,hx⟩ := hx
    exact hx (by rw [hp,h,map_zero])
  · obtain ⟨y,hy⟩ := hy
    exact hy (by rw [hq,h,map_zero])

theorem General.and {P Q : X → Prop} (h : General P) (k : General Q) :
    General (fun x => P x ∧ Q x) := by
  obtain ⟨f,hf,hx,ha⟩ := h
  obtain ⟨g,hg,hy,hb⟩ := k
  refine ⟨_,hf.mul hg,both hf hg hx hy,fun x he => ?_⟩
  exact ⟨ha _ (mul_ne_zero_iff.mp he).1,hb _ (mul_ne_zero_iff.mp he).2⟩

omit [FiniteDimensional ℝ X] in
theorem General.mono {P Q : X → Prop} (h : General P) (k : ∀ x, P x → Q x) :
    General Q := by
  obtain ⟨f,hf,hx,ha⟩ := h
  exact ⟨f,hf,hx,fun x he => k _ (ha _ he)⟩

omit [FiniteDimensional ℝ X] in
theorem General.some {P : X → Prop} (h : General P) : ∃ x, P x := by
  obtain ⟨_,_,⟨x,hx⟩,h⟩ := h
  exact ⟨x,h _ hx⟩

theorem General.all {ι : Type*} (S : Finset ι) {P : ι → X → Prop}
    (h : ∀ i ∈ S, General (P i)) : General (fun x => ∀ i ∈ S, P i x) := by
  induction S using Finset.induction with
  | empty => exact ⟨_,.const 1,⟨0,one_ne_zero⟩,fun _ _ _ hi => False.elim (notMem_empty _ hi)⟩
  | @insert i S hi ih =>
    refine ((h i (mem_insert_self ..)).and
      (ih fun j hj => h j (mem_insert_of_mem hj))).mono ?_
    intro x h' j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact h'.1
    exact h'.2 j hj

omit [FiniteDimensional ℝ X] in
theorem general_injective [FiniteDimensional ℝ D] (T : X → D →ₗ[ℝ] V)
    (h : ∀ v, PMap (fun x => T x v)) {a : X} (ha : Function.Injective (T a)) :
    General (fun x => Function.Injective (T x)) := by
  obtain ⟨S,hS⟩ := (T a).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  let b := finBasis ℝ D
  let L (x : X) := S.comp (T x)
  let M (x : X) := LinearMap.toMatrix b b (L x)
  have hm (i j) : IsPoly (fun x => M x i j) := by
    simp only [M,LinearMap.toMatrix_apply]
    exact h (b j) ((b.coord i).comp S)
  have hd : IsPoly (fun x => (M x).det) := by
    simp only [Matrix.det_apply']
    exact IsPoly.sum _ (z:=fun σ x => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, M x (σ i) i) fun σ _ =>
        (IsPoly.const _).mul (poly_product _ (z:=fun i x => M x (σ i) i)
          fun i _ => hm _ _)
  refine ⟨_,hd,⟨a,?_⟩,fun x hx v w he => ?_⟩
  · simp [M,L,hS]
  · rw [← show (LinearMap.toMatrix b b (L x)).det = (M x).det from rfl,
        LinearMap.det_toMatrix] at hx
    apply ((L x).equivOfDetNeZero hx).injective
    exact congrArg S he

end RankCompetition.TR05.Group
