module

public import EvenAnchor.Columns

/-! The four prescribed coefficient blocks and their real gate weights. -/
@[expose] public section
namespace MultiplicationBudget.Even32.Manuscript
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
noncomputable section


def c (v : V) : Fin 4 → ℝ := ![4+v 0,8+v 1,8+v 2,4+v 3]
def d (v : V) : Fin 6 → ℝ := ![-8+v 4,8+v 5,-4+v 6,v 7,2+v 8,-2+v 9]
def b (v : V) : Fin 3 → ℝ := ![v 10,v 11,v 12]
def e (v : V) : Fin 3 → ℝ := ![64+v 13,64+v 14,32+v 15]

theorem quartic_form (v : V) :
    quartic v = X^4 + C (c v 3)*X^3 + C (c v 2)*X^2 + C (c v 1)*X + C (c v 0) := by
  have h : (fun i => C (v i)*axis 0 4 i) = fun i =>
      (if i = 0 then C (v 0)*X^0 else 0) +
      (if i = 1 then C (v 1)*X^1 else 0) +
      (if i = 2 then C (v 2)*X^2 else 0) +
      (if i = 3 then C (v 3)*X^3 else 0) := by
    funext i
    fin_cases i <;> norm_num [axis]
  unfold quartic vary
  rw [h]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold c c₀
  norm_num [map_ofNat]
  ring

theorem sextic_form (v : V) :
    sextic v = X^6 + C (d v 5)*X^5 + C (d v 4)*X^4 + C (d v 3)*X^3 +
      C (d v 2)*X^2 + C (d v 1)*X + C (d v 0) := by
  have h : (fun i => C (v i)*axis 4 10 i) = fun i =>
      (if i = 4 then C (v 4)*X^0 else 0) +
      (if i = 5 then C (v 5)*X^1 else 0) +
      (if i = 6 then C (v 6)*X^2 else 0) +
      (if i = 7 then C (v 7)*X^3 else 0) +
      (if i = 8 then C (v 8)*X^4 else 0) +
      (if i = 9 then C (v 9)*X^5 else 0) := by
    funext i
    fin_cases i <;> norm_num [axis]
  unfold sextic vary
  rw [h]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold d d₀
  norm_num [map_ofNat]
  ring

theorem offset_form (v : V) :
    offset v = C (b v 0) + C (b v 1)*X + C (b v 2)*X^2 := by
  have h : (fun i => C (v i)*axis 10 13 i) = fun i =>
      (if i = 10 then C (v 10)*X^0 else 0) +
      (if i = 11 then C (v 11)*X^1 else 0) +
      (if i = 12 then C (v 12)*X^2 else 0) := by
    funext i
    fin_cases i <;> norm_num [axis]
  unfold offset vary
  rw [h]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold b
  norm_num [map_ofNat]

theorem tail_form (v : V) :
    tail v = C (e v 0) + C (e v 1)*X + C (e v 2)*X^2 := by
  have h : (fun i => C (v i)*axis 13 16 i) = fun i =>
      (if i = 13 then C (v 13)*X^0 else 0) +
      (if i = 14 then C (v 14)*X^1 else 0) +
      (if i = 15 then C (v 15)*X^2 else 0) := by
    funext i
    fin_cases i <;> norm_num [axis]
  unfold tail vary
  rw [h]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold e e₀
  norm_num [map_ofNat]
  ring

theorem value_degree (v : V) : (value v).natDegree = 16 ∧ (value v).coeff 16 = 1 := by
  rw [value,sextic_form,quartic_form,offset_form,tail_form]
  constructor
  · compute_degree!
  · compute_degree!

end
end MultiplicationBudget.Even32.Manuscript
