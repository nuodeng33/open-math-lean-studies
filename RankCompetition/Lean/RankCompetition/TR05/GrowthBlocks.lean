module

public import RankCompetition.TR05.GrowthRank

/-!
A common open set compares every intermediate tuple obtained by
replacing a subset of the parameters. Each single replacement factors
through a configuration with just one extra point.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

variable {X D V : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup V] [Module ℝ V]
    {m n : ℕ}

def assemble (T : X → D →ₗ[ℝ] V) (x : Fin n → X) : (Fin n → D) →ₗ[ℝ] V where
  toFun u := ∑ i, T (x i) (u i)
  map_add' u v := by simp [sum_add_distrib]
  map_smul' a u := by simp [smul_sum]

omit [AddCommGroup X] [Module ℝ X] in
theorem assemble_apply (T : X → D →ₗ[ℝ] V) (x : Fin n → X) (u : Fin n → D) :
    assemble T x u = ∑ i, T (x i) (u i) := rfl

theorem poly_assemble {T : X → D →ₗ[ℝ] V} (hp : ∀ u, PMap (fun x => T x u))
    (u : Fin n → D) : PMap (fun x : Fin n → X => assemble T x u) :=
  PMap.sum univ (z:=fun i (x : Fin n → X) => T (x i) (u i)) fun i _ => (hp _).comp (PMap.proj i)

omit [AddCommGroup X] [Module ℝ X] in
theorem block_mem (T : X → D →ₗ[ℝ] V) (x : Fin n → X) (i : Fin n) (u : D) :
    T (x i) u ∈ (assemble T x).range := by
  refine ⟨Pi.single i u,?_⟩
  rw [assemble_apply,sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

omit [AddCommGroup X] [Module ℝ X] in
theorem assemble_le (T : X → D →ₗ[ℝ] V) {x : Fin n → X} {y : Fin m → X}
    (h : ∀ i, ∃ j, x i = y j) : (assemble T x).range ≤ (assemble T y).range := by
  rintro _ ⟨u,rfl⟩
  rw [assemble_apply]
  refine Submodule.sum_mem _ ?_
  intro i _
  obtain ⟨j,hj⟩ := h i
  rw [hj]
  exact block_mem ..

def blend (s : Finset (Fin n)) : (Fin n → X) × (Fin n → X) →ₗ[ℝ] (Fin n → X) where
  toFun z i := if i ∈ s then z.2 i else z.1 i
  map_add' z w := by ext i; by_cases h : i ∈ s <;> simp [h]
  map_smul' a z := by ext i; by_cases h : i ∈ s <;> simp [h]

def enlarged (s : Finset (Fin n)) (i : Fin n) :
    (Fin n → X) × (Fin n → X) →ₗ[ℝ] (Fin (n+1) → X) where
  toFun z := Fin.cons (z.2 i) (blend s z)
  map_add' z w := by
    ext j
    cases j using Fin.cases <;> simp
  map_smul' a z := by
    ext j
    cases j using Fin.cases <;> simp

theorem blend_onto (s : Finset (Fin n)) :
    Function.Surjective (blend (X:=X) s) := by
  intro x
  refine ⟨(x,x),?_⟩
  ext j
  simp [blend]

theorem enlarged_onto {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    Function.Surjective (enlarged (X:=X) s i) := by
  intro x
  let y (j : Fin n) := x j.succ
  refine ⟨(y,Function.update y i (x 0)),?_⟩
  ext j
  cases j using Fin.cases with
  | zero => simp [enlarged]
  | succ j =>
    by_cases h : j ∈ s
    · have he : j ≠ i := ne_of_mem_of_not_mem h hi
      simp [enlarged,blend,h,he,y]
    · simp [enlarged,blend,h,y]

theorem exchange (T : X → D →ₗ[ℝ] V) (s : Finset (Fin n)) (i : Fin n)
    (z : (Fin n → X) × (Fin n → X)) :
    (assemble T (blend s z)).range ≤ (assemble T (enlarged s i z)).range ∧
    (assemble T (blend (insert i s) z)).range ≤ (assemble T (enlarged s i z)).range := by
  constructor
  · refine assemble_le T fun j => ⟨j.succ,?_⟩
    simp [enlarged]
  · apply assemble_le
    intro j
    by_cases e : j = i
    · subst j;exact ⟨0,by simp [blend,enlarged]⟩
    · exact ⟨j.succ,by simp [blend,enlarged,e]⟩

end Growth
end RankCompetition.TR05.Group
