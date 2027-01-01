import CmChain
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

namespace CyclicCM
open Finset
variable {I M : Type} [DecidableEq I] [AddCommGroup M]

def plain (v : Finset I → M) (u : Finset I) : Prop :=
  v u = v ∅ + ∑ i ∈ u, (v {i} - v ∅)

omit [DecidableEq I] in
theorem single_plain (v : Finset I → M) (i : I) : plain v {i} := by
  simp [plain]

theorem join_plain {v : Finset I → M} {u w : Finset I}
    (hu : plain v u) (hw : plain v w) (d : Disjoint u w)
    (arrow : v u + v w = v (u ∪ w) + v ∅) : plain v (u ∪ w) := by
  unfold plain at hu hw ⊢
  rw [hu,hw] at arrow
  apply add_right_cancel (b:= v ∅)
  rw [sum_union d,← arrow]
  abel

variable [Fintype I]
theorem covers {v : Finset I → M} {i : I}
    (h : plain v (univ.erase i)) (anti : v (univ.erase i) = -v {i}) :
    (∑ j, (v {j} - v ∅)) = -(2:ℤ) • v ∅ := by
  rw [← sum_erase_add _ _ (mem_univ i)]
  unfold plain at h
  rw [anti] at h
  rw [show (∑ j ∈ univ.erase i, (v {j} - v ∅)) =
      -v {i} - v ∅ by rw [add_comm] at h; exact eq_sub_of_add_eq h.symm]
  rw [neg_smul,two_smul]
  abel

variable {J : Type} [Fintype J]
def visits (u : J → Finset I) (c : J → ℤ) (i : I) :=
  ∑ j, if i ∈ u j then c j else 0

theorem combine {v : Finset I → M} (u : J → Finset I) (c : J → ℤ)
    (hv : ∀ j, plain v (u j)) :
    ∑ j, c j • v (u j) =
      mass c • v ∅ + ∑ i, visits u c i • (v {i} - v ∅) := by
  have h1 (j : J) : c j • v (u j) =
      c j • v ∅ + ∑ i, (if i ∈ u j then c j else (0:ℤ)) • (v {i} - v ∅) := by
    rw [hv j,smul_add,smul_sum]
    simp only [ite_smul,zero_smul,← sum_filter]
    simp
  simp only [h1,sum_add_distrib,visits,mass,sum_smul]
  congr 1
  rw [sum_comm]

inductive Made (v : Finset I → M) : Finset I → Prop
  | start (i : I) : Made v {i}
  | merge {u w : Finset I} (hu : Made v u) (hw : Made v w)
      (d : Disjoint u w) (r : v u + v w = v (u ∪ w) + v ∅) : Made v (u ∪ w)

omit [Fintype I] in
theorem made_plain {v : Finset I → M} {s : Finset I} (h : Made v s) : plain v s := by
  induction h with
  | start i => exact single_plain v i
  | merge _ _ d r a b => exact join_plain a b d r

theorem eliminate {v : Finset I → M} (u : J → Finset I) (c : J → ℤ)
    (i : I) (h : Made v (univ.erase i)) (anti : v (univ.erase i) = -v {i})
    (hv : ∀ j, Made v (u j))
    (balanced : ∀ a, mass c = 2 * visits u c a) :
    ∑ j, c j • v (u j) = 0 := by
  rw [combine u c (fun j => made_plain (hv j))]
  have he : ∀ a, visits u c a = visits u c i := fun a => by
    have l := balanced a
    have r := balanced i
    omega
  simp_rw [fun a => he a]
  rw [← smul_sum,covers (made_plain h) anti,smul_smul,balanced i]
  simp [mul_comm (visits u c i) (2:ℤ)]

def label (s : Finset I) (i : I) : ℤ := if i ∈ s then -1 else 1

omit [Fintype I] in
theorem sign_sum (u : J → Finset I) (c : J → ℤ) (i : I) :
    ∑ j, c j * label (u j) i = mass c - 2 * visits u c i := by
  simp only [mass,visits,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold label
  split <;> ring

theorem switches {v : Finset I → M} (u : J → Finset I) (c : J → ℤ)
    (i : I) (h : Made v (univ.erase i)) (anti : v (univ.erase i) = -v {i})
    (hv : ∀ j, Made v (u j))
    (balance : ∀ a, ∑ j, c j * label (u j) a = 0) :
    ∑ j, c j • v (u j) = 0 := by
  refine eliminate u c i h anti hv fun a => ?_
  have ha := balance a
  rw [sign_sum] at ha
  omega

end CyclicCM
