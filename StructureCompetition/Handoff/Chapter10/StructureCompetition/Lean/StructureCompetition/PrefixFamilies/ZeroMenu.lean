module

public import StructureCompetition.PrefixFamilies.Targets

/-! PREFIX-CONTACT §1. Finite menus have zero-budget maxima two, including the closure test. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable {Θ : Set Parameters} {r : ℕ}

def entry (i : ℕ) (v : VectorAt r) := if h : i < r+1 then v ⟨i,h⟩ else 0

theorem entry_vector (p : ℝ[X]) (d : p.natDegree ≤ r) (i : ℕ) :
    entry i (vector r p) = p.coeff i := by
  unfold entry
  split
  · rfl
  exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

def equation (θ : Parameters) (x : VectorAt r) :=
  entry 3 x - θ.u*entry 4 x - θ.v*entry 5 x - θ.w*entry 6 x

def equations (Θ : Set Parameters) (r : ℕ) :=
  ⋃ θ ∈ Θ, {x : VectorAt r | equation θ x = 0}

theorem closed_equations (fin : Θ.Finite) : IsClosed (equations Θ r) := by
  have cont (i : ℕ) : Continuous (entry (r := r) i) := by
    unfold entry
    by_cases h : i < r+1
    · simp only [dite_eq_left h]; exact continuous_apply _
    simp only [dite_eq_right h];exact continuous_const
  apply fin.isClosed_biUnion
  intro θ _
  exact isClosed_eq ((((cont 3).sub (continuous_const.mul (cont 4))).sub
    (continuous_const.mul (cont 5))).sub (continuous_const.mul (cont 6))) continuous_const

theorem closure_zero (fin : Θ.Finite) : closure (image Θ 0 r) ⊆ equations Θ r := by
  refine closure_minimal ?_ (closed_equations fin)
  rintro _ ⟨p,d,_,⟨θ,hθ,run⟩,rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨θ,hθ,?_⟩
  change equation θ (vector r p) = 0
  simp only [equation,entry_vector p d.le]
  exact ((mem_space _).mp (runs_zero.mp run)).2

def bump (x : VectorAt r) (t : ℝ) : VectorAt r :=
  fun i => x i + if i.val = 3 then t else 0

theorem bump_eq (hr : 3 ≤ r) (x : VectorAt r) (t : ℝ) (θ : Parameters) :
    equation θ (bump x t) = equation θ x + t := by
  have fixed (i : ℕ) (hi : i ≠ 3) : entry i (bump x t) = entry i x := by
    unfold entry
    split <;> simp [bump,hi]
  have shift : entry 3 (bump x t) = entry 3 x + t := by
    simp [entry,show 3 < r+1 by omega,bump]
  rw [equation,equation,shift,fixed 4 (by decide),fixed 5 (by decide),fixed 6 (by decide)]
  ring

theorem bounded_zero {S : Set (VectorAt r)} (op : IsOpen S) (ne : S.Nonempty)
    (fin : Θ.Finite) (sub : S ⊆ closure (image Θ 0 r)) : r ≤ 2 := by
  by_contra! hi
  obtain ⟨x,hx⟩ := ne
  have cont : Continuous (bump x) := continuous_pi fun i => by
    by_cases h : i.val = 3
    · simp only [bump,h,ite_true];exact continuous_const.add continuous_id
    simp only [bump,h,ite_false];exact continuous_const
  have hz : (0:ℝ) ∈ (bump x) ⁻¹' S := by
    have e : bump x 0 = x := by ext i;simp [bump]
    exact Set.mem_preimage.mpr (e.symm ▸ hx)
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp (op.preimage cont) 0 hz
  apply Set.Ioo_infinite hδ
  refine (fin.image fun θ => -equation θ x).subset ?_
  intro t ht
  have hball : t ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2
  obtain ⟨θ,hθ,eq⟩ := Set.mem_iUnion₂.mp (closure_zero fin (sub (h hball)))
  change equation θ (bump x t) = 0 at eq
  rw [bump_eq hi] at eq
  exact ⟨θ,hθ,by linarith⟩

theorem zero_maxima (fin : Θ.Finite) (hne : Θ.Nonempty) :
    IsGreatest {r | hasOpen Θ 0 r} 2 ∧ IsGreatest {r | hasDense Θ 0 r} 2 := by
  obtain ⟨θ,hθ⟩ := hne
  have all : image Θ 0 2 = domain 2 := complete_image fun _ d =>
    ⟨θ,hθ,runs_zero.mpr (small_mem θ d.le)⟩
  obtain ⟨op,dn⟩ := complete_max all
  exact ⟨⟨op,fun _ h => bounded_zero isOpen_interior h fin
    (interior_subset.trans subset_closure)⟩,
    ⟨dn,fun _ h => bounded_zero (domain_open _) (domain_nonempty _) fin h⟩⟩

end
end StructureCompetition.PrefixFamilies
