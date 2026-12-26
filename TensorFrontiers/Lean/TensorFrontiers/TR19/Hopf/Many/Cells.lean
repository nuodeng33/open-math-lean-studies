module

public import TensorFrontiers.TR19.Hopf.Many.Statement

/-! Product cochains on an arbitrary finite family of spheres. Each summand of the differential deletes a vertex in one factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf.Many

open Borsuk Function

variable {k : ℕ} {n : Fin k → ℕ}

abbrev Box (n : Fin k → ℕ) := ∀ i, List (Point (n i))
abbrev Co (n : Fin k → ℕ) := Box n → Bit

def Sub (D C : Box n) : Prop := ∀ i, (D i).Sublist (C i)

def edge (i : Fin k) : Co n →+ Co n := AddMonoidHom.mk'
  (fun f C => cob (fun x => f (update C i x)) (C i))
  (by
    intro f g
    funext C
    exact congrFun (cob_add (fun x => f (update C i x)) (fun x => g (update C i x))) (C i))

theorem edge_apply (i : Fin k) (f : Co n) (C : Box n) :
    edge i f C = cob (fun x => f (update C i x)) (C i) := rfl

theorem edge_edge (i : Fin k) (f : Co n) : edge i (edge i f) = 0 := by
  funext C
  simp only [edge_apply,update_self,update_idem,Pi.zero_apply]
  exact congrFun (cob_cob (fun x => f (update C i x))) _

theorem edge_comm (i j : Fin k) (f : Co n) : edge i (edge j f) = edge j (edge i f) := by
  by_cases hij : i = j
  · rw [hij]
  funext C
  simp only [edge_apply,update_of_ne hij,update_of_ne (Ne.symm hij),update_comm (Ne.symm hij)]
  exact cob_through (atBoundary (C j)) (fun x y => f (update (update C i x) j y)) (C i)

def faces (s : Finset (Fin k)) : Co n →+ Co n := ∑ i ∈ s, edge i

theorem faces_apply (s : Finset (Fin k)) (f : Co n) :
    faces s f = ∑ i ∈ s, edge i f := by simp [faces]

theorem faces_edge (s : Finset (Fin k)) (i : Fin k) (f : Co n) :
    faces s (edge i f) = edge i (faces s f) := by
  simp only [faces_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => edge_comm j i f

theorem square_zero (s : Finset (Fin k)) (f : Co n) : faces s (faces s f) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [faces_apply]
  | @insert i s hi ih =>
    have h (g : Co n) : faces (insert i s) g = edge i g + faces s g := by
      rw [faces_apply,Finset.sum_insert hi,faces_apply]
    rw [h,h,map_add,map_add,edge_edge,ih,faces_edge,zero_add,add_zero]
    funext C
    exact twice _

abbrev diff : Co n →+ Co n := faces Finset.univ

theorem diff_zero {C : Box n} {f : Co n} (h : ∀ D, Sub D C → f D = 0) : diff f C = 0 := by
  rw [diff,faces_apply,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply cob_faces
  intro l hl _
  apply h
  intro j
  by_cases he : j = i
  · subst j
    rwa [update_self]
  rw [update_of_ne he]

theorem diff_congr {C : Box n} {f g : Co n} (h : ∀ D, Sub D C → f D = g D) :
    diff f C = diff g C := by
  have eq : diff (f + g) C = 0 := diff_zero fun D hd => by simp [h D hd]
  rw [map_add,Pi.add_apply] at eq
  grind

theorem diff_mul (b : Bit) (f : Co n) : diff (fun D => b * f D) = fun D => b * diff f D := by
  rcases (by decide : ∀ a : Bit, a=0 ∨ a=1) b with rfl|rfl
  · funext C
    rw [zero_mul]
    exact diff_zero (fun _ _ => zero_mul _)
  simp

def move (i : Fin k) (C : Box n) : Box n := update C i ((C i).map Neg.neg)
def pullback (i : Fin k) (f : Co n) : Co n := fun C => f (move i C)

theorem pull_edge (i j : Fin k) (f : Co n) :
    pullback i (edge j f) = edge j (pullback i f) := by
  funext C
  by_cases hij : i = j
  · subst j
    simp only [edge_apply,pullback,move,update_self,update_idem]
    exact cob_map Neg.neg (fun x => f (update C i x)) (C i)
  simp only [edge_apply,pullback,move,update_of_ne hij,update_of_ne (Ne.symm hij),update_comm hij]

theorem pull_diff (i : Fin k) (f : Co n) :
    pullback i (diff f) = diff (pullback i f) := by
  funext C
  simp only [pullback,diff,faces_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => congrFun (pull_edge i j f) C

end TensorFrontiers.TR19.Hopf.Many
