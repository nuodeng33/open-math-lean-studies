module

public import StructureCompetition.Triangulation.StretchSpec

/-! Barycentric coordinates on the triangulation of a closed strip. Equal wall values at a vertex use one label. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {n : ℕ}

structure Level (V T : Type) (n : ℕ) where
  key : Fin (n+1) → V → T
  value : T → ℝ
  faithful : Function.Injective value
  ordered : ∀ v, Monotone (fun i => value (key i v))

namespace Prism

def label (v : V) : ℕ := (Fintype.equivFin V v).val

lemma label_injective : Function.Injective (label : V → ℕ) :=
  fun _ _ e => (Fintype.equivFin V).injective (Fin.ext e)

def base (z : V × T → ℝ) (v : V) : ℝ := ∑ t, z (v,t)

def weight (b : V → ℝ) (x : V → ℝ) : ℝ := ∑ v, x v * b v

def total (h : Level V T n) (z : V × T → ℝ) : ℝ := weight (fun p => h.value p.2) z

def level (h : Level V T n) (i : Fin (n+1)) (v : V) := h.value (h.key i v)

def floorAt (h : Level V T n) (i : Fin (n+1)) := weight (level h i)

def Next (i j : Fin (n+1)) := i ≤ j ∧ ∀ k, k ≤ i ∨ j ≤ k

def Cell (h : Level V T n) (i j : Fin (n+1)) (p : ℕ) (z : V × T → ℝ) :=
  ∀ v t, 0 < z (v,t) →
    (t = h.key i v ∧ p ≤ label v) ∨ (t = h.key j v ∧ label v ≤ p)

def domain (h : Level V T n) (K : Set (V → ℝ)) : Set (V × T → ℝ) :=
  {z | normalized z ∧ base z ∈ K ∧ ∃ i j p, Next i j ∧ Cell h i j p z}

lemma base_sum (z : V × T → ℝ) : ∑ v, base z v = ∑ a, z a :=
  (Fintype.sum_prod_type z).symm

lemma base_normal {z : V × T → ℝ} (hz : normalized z) : normalized (base z) :=
  ⟨fun _ => Finset.sum_nonneg fun _ _ => hz.1 _,(base_sum _).trans hz.2⟩

lemma weighted_base (z : V × T → ℝ) (b : V → ℝ) :
    weight b (base z) = ∑ a, z a * b a.1 := by
  rw [Fintype.sum_prod_type]
  simp only [weight,base,Finset.sum_mul]

end Prism

end
end StructureCompetition.Triangulation
