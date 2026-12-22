module

public import EvenAnchor.Variations

/-! Coefficient directions in C,D,B,E order. Only the two monic coefficients are held fixed. -/
@[expose] public section
namespace MultiplicationBudget.Even32.Manuscript
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
noncomputable section


def c₀ : ℝ[X] := (X^2+2*X+2)^2
def d₀ : ℝ[X] := (X^4-4)*(X^2-2*X+2)
def e₀ : ℝ[X] := 32*(X^2+2*X+2)

def axis (l r : ℕ) (j : Fin 16) : ℝ[X] :=
  if l ≤ j.val ∧ j.val < r then X^(j.val-l) else 0

def quartic := vary c₀ (axis 0 4)
def sextic := vary d₀ (axis 4 10)
def offset := vary 0 (axis 10 13)
def tail := vary e₀ (axis 13 16)

def value (v : V) : ℝ[X] :=
  sextic v * (quartic v * (sextic v + offset v) + tail v) + C 256

theorem origin_product : c₀*d₀ + e₀ = (X^8+16)*(X^2+2*X+2) := by
  unfold c₀ d₀ e₀
  ring

theorem anchor : value 0 = X^16 := by
  simp only [value,quartic,sextic,offset,tail,vary_zero,add_zero,origin_product]
  rw [show C (256:ℝ) = (256:ℝ[X]) from map_natCast C 256]
  unfold d₀
  ring

def columns (j : Fin 16) : ℝ[X] :=
  if j.val < 4 then d₀^2 * X^j.val
  else if j.val < 10 then (2*c₀*d₀+e₀)*X^(j.val-4)
  else if j.val < 13 then (c₀*d₀)*X^(j.val-10)
  else d₀*X^(j.val-13)

theorem value_jets : Jets value columns := by
  have hc := Jets.vary c₀ (axis 0 4)
  have hd := Jets.vary d₀ (axis 4 10)
  have hb := Jets.vary 0 (axis 10 13)
  have he := Jets.vary e₀ (axis 13 16)
  have h := (hd.mul ((hc.mul (hd.add hb)).add he)).add (Jets.constant (C 256))
  simp only [vary_zero,add_zero] at h
  unfold value quartic sextic offset tail
  convert h using 1
  funext j
  fin_cases j <;> norm_num [axis,columns] <;> ring

theorem derivative_columns :
    HasStrictFDerivAt (lowMap value) (fderiv ℝ (lowMap value) 0) 0 ∧
    LinearMap.toMatrix' (fderiv ℝ (lowMap value) 0).toLinearMap =
      (fun i j => (columns j).coeff i.val : Matrix (Fin 16) (Fin 16) ℝ) :=
  value_jets.matrix

end
end MultiplicationBudget.Even32.Manuscript
