import JetRows
import Mathlib.Topology.Continuous
import Mathlib.Algebra.Polynomial.Roots

namespace JetChoices

open Matrix Finset Polynomial

/-- Input from geometry. The individual vertical jet has nonzero multiplier.
    Density and openness are for the parameter variety, not for a product
    topology on the field entries. -/
structure Data (ι K G : Type) [Fintype ι] [DecidableEq ι] [Field K] [TopologicalSpace G] where
  r : Rows ι K
  span : Full r
  orbit : ℤ → G
  dense : DenseRange orbit
  test : G → Matrix ι ι K
  openGood : IsOpen {x | (test x).det ≠ 0}
  vert : (ι → K) → G
  u : ι → K
  units : ∀ i, u i ≠ 0
  vertical : ∀ t, test (vert t) = slide r (fun i => u i * t i)

variable {ι K G : Type} [Fintype ι] [DecidableEq ι] [Field K] [TopologicalSpace G]

def Pass (D : Data ι K G) (k : ℤ) := (D.test (D.orbit k)).det ≠ 0

theorem actual (D : Data ι K G) : ∃ k, Pass D k := by
  obtain ⟨b,hb⟩ := binaryStep D.r D.span
  let t := fun i => (bit b i : K) / D.u i
  have ht : (fun i => D.u i * t i) = bit b := by
    funext i
    exact mul_div_cancel₀ _ (D.units i)
  have hit : (D.test (D.vert t)).det ≠ 0 := by
    rw [D.vertical,ht]
    exact hb
  exact D.dense.exists_mem_open D.openGood ⟨D.vert t,hit⟩

def Counts (D : Data ι K G) (p : ℤ[X]) : Prop :=
  p.natDegree ≤ 2*Fintype.card ι ∧ ∀ k : ℤ, Pass D k ↔ 0 < p.eval k

theorem genuine (D : Data ι K G) (p : ℤ[X]) (h : Counts D p) : p ≠ 0 := by
  obtain ⟨k,hk⟩ := actual D
  have hv := (h.2 k).mp hk
  intro e
  rw [e,Polynomial.eval_zero] at hv
  exact lt_irrefl _ hv

theorem misses (D : Data ι K G) (p : ℤ[X]) (h : Counts D p)
    (hp : ∀ k : ℤ, 0 ≤ p.eval k) :
    ∃ F : Finset ℤ, F.card ≤ 2*Fintype.card ι ∧ ∀ k, k ∉ F → Pass D k := by
  have ne := genuine D p h
  refine ⟨p.roots.toFinset,?_,?_⟩
  · exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _ |>.trans h.1)
  intro k hk
  apply (h.2 k).mpr
  apply lt_of_le_of_ne (hp k)
  intro he
  exact hk (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ne).mpr he.symm))

end JetChoices
