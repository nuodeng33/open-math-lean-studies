module

public import TensorFrontiers.TR10.Cubic.Verify.Witness
public import Mathlib.Algebra.Field.Subfield.Basic

/-! The constructed tensor has entries in every subfield of the complex numbers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10

namespace Cubic.Verify

open Upper Upper.Check
variable {n m : ℕ} {F : Fin m → Fin 4 → Fin n} {p : Fin m → Fin n → ℂ} {c : Fin m → ℂ}

section Fields
variable (K : Subfield ℂ)

theorem col_mem (hc : Circuits θ F p c) (u : Fin m) (i : Fin n) :
    p u i ∈ K := by
  by_cases h : p u i = 0
  · rw [h]
    exact K.zero_mem
  obtain ⟨j,rfl⟩ := (present hc u i).mp h
  rw [hc.signed]
  fin_cases j <;> simp [minors,θ,curve_det] <;>
    repeat' first | apply K.mul_mem | apply K.sub_mem | exact natCast_mem K _

theorem weight_mem (hc : Circuits θ F p c) (u : Fin m) :
    c u ∈ K := by
  rw [eq_inv_of_mul_eq_one_left (hc.inverse u)]
  exact K.inv_mem (K.prod_mem fun _ _ => col_mem K hc _ _)

theorem two_mem : (2 : ℂ) ∈ K := by
  exact_mod_cast natCast_mem K 2

theorem projector_mem (a : Fin 4) (i j : Fin n) :
    projector θ duals tag a i j ∈ K := by
  unfold projector
  apply K.sub_mem
  · split
    · exact K.one_mem
    exact K.zero_mem
  split
  · have hh (r : Fin 3) : θ j r ∈ K := by
      fin_cases r <;> simp [θ,curve]
      repeat' first | apply K.pow_mem | exact natCast_mem K _
    have hd (r : Fin 3) : duals i r ∈ K := by
      unfold duals
      generalize (⟨i.val % 3, by omega⟩ : Fin 3) = k
      generalize i.val / 3 * 3 = x
      fin_cases k <;> fin_cases r <;>
        simp [bases,lag] <;>
        repeat' first
          | exact K.one_mem
          | exact two_mem K
          | exact natCast_mem K _
          | apply K.neg_mem
          | apply K.mul_mem
          | apply K.add_mem
          | apply K.sub_mem
          | apply K.inv_mem
    unfold eval
    exact K.sum_mem fun i _ => K.mul_mem (hd i) (hh i)
  exact K.zero_mem

theorem a_mem (w : Witness n m) (u : Fin m) (i : Fin n) : w.data.A u i ∈ K := by
  unfold Upper.Data.A variation
  apply K.sum_mem
  intro a _
  apply K.sum_mem
  intro v _
  exact K.mul_mem (col_mem K w.signed _ _)
    (K.mul_mem (projector_mem K _ _ _) (intCast_mem K _))

theorem b_mem (w : Witness n m) (u : Fin m) (i : Fin n) : w.data.B u i ∈ K := by
  unfold Upper.Data.B variation
  apply K.sum_mem
  intro a _
  apply K.sum_mem
  intro v _
  refine K.mul_mem (col_mem K w.signed u v) (K.mul_mem (projector_mem K a i v) ?_)
  change secondary (fun t => w.F t 0) (primaryEdge w.f) (secondaryEdge w.b) a u v ∈ K
  exact K.sub_mem (K.div_mem (K.mul_mem (K.sum_mem fun _ _ => intCast_mem K _)
    (intCast_mem K _)) (two_mem K)) (K.div_mem (intCast_mem K _) (two_mem K))

theorem centre_mem {x y z : Jet} (hx : ∀ i, x i ∈ K) (hy : ∀ i, y i ∈ K)
    (hz : ∀ i, z i ∈ K) : centre x y z ∈ K := by
  unfold centre stable direct
  repeat' first
    | exact hx _
    | exact hy _
    | exact hz _
    | exact two_mem K
    | apply K.add_mem
    | apply K.mul_mem
    | apply K.sub_mem
    | apply K.inv_mem

theorem jet_mem (w : Witness n m) (u : Fin m) (i : Fin n) (d : Fin 4) :
    jets w.p w.data.A w.data.B 0 u i d ∈ K := by
  fin_cases d
  · exact col_mem K w.signed u i
  · exact a_mem K w u i
  · exact b_mem K w u i
  exact K.zero_mem

theorem h_mem (w : Witness n m) (i j k : Fin n) : w.data.H i j k ∈ K := by
  change core w.c w.p w.data.A w.data.B i j k ∈ K
  unfold core target
  apply K.sum_mem
  intro t _
  apply K.mul_mem (weight_mem K w.signed t)
  exact centre_mem K (jet_mem K w t i) (jet_mem K w t j) (jet_mem K w t k)

theorem target_mem (w : Witness n m) (i j k : Fin n ⊕ Fin m) :
    w.data.T i j k ∈ K := by
  change Normalize.extend w.data.H w.p i j k ∈ K
  cases i <;> cases j <;> cases k <;>
    simp only [Normalize.extend] <;>
    first
      | exact h_mem K w _ _ _
      | exact K.zero_mem
      | exact K.mul_mem (col_mem K w.signed _ _) (col_mem K w.signed _ _)

end Fields
end Cubic.Verify
end TensorFrontiers.TR10
