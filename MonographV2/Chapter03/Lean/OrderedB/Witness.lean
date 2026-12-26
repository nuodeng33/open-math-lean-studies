module

public import OrderedB.Dominance

/-! Direct gate values and the old graph through the second regular point. All computations use ordinary monic division. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

def z0 : Rest ℝ := ![2,-1,-2,-2,1,0,0,1,0,0,-1,2,-2,-1,0,-1,-1,1,-2,-2,-1,-1,-2,1,2,2,2,2,-2]

lemma slots (b : Bool) :
    weights b 0 = assemble z0 (if b then 2 else 0) (if b then -5 else -2) := by
  cases b <;> funext i <;> fin_cases i <;> norm_num [weights,point,assemble,z0]

namespace Example

def octic : ℝ[X] := (X^4 + 3*X^2 - X) * (X^4 + 2*X^2 - 2*X)
def twelfth : ℝ[X] := (octic - 2*X + X^2) * (X^4 + X^2)
def twentieth : ℝ[X] := (twelfth - 2*X) * (octic - X + 2*X^2 - 2*X^4)
def finalFactor : ℝ[X] := twelfth - 2*X - 2*X^2 - X^4 - octic
def lastGate : ℝ[X] := (twentieth - X - X^4 - octic + twelfth) * finalFactor
def output : ℝ[X] :=
  -2 + X + 2*X^2 + 2*X^4 + 2*octic + 2*twelfth - 2*twentieth + lastGate

def D : ℝ[X] := finalFactor - 2
def V : ℝ[X] := X^8 + 5*X^6 - 3*X^5 + 5*X^4 - 8*X^3 + 8*X^2 - 4*X + 3
def W : ℝ[X] := X^4 + X^2
def L : ℝ[X] := -(9*X^6) + 5*X^5 - 15*X^4 + 10*X^3 - 7*X^2 - 2*X - 2
def P : ℝ[X] :=
  -(5*X^11) + 7*X^10 - 27*X^9 + 53*X^8 - 61*X^7 + 112*X^6 -
    97*X^5 + 76*X^4 - 36*X^3 + 20*X^2 - 3*X + 10
def R : ℝ[X] := 4*X^8 + 20*X^6 - 12*X^5 + 28*X^4 - 32*X^3 + 18*X^2 + 7*X + 6



theorem expanded :
    D = X^12 + 6*X^10 - 3*X^9 + 10*X^8 - 11*X^7 + 4*X^6 - 7*X^5 -
        4*X^4 + 6*X^3 - 4*X^2 - 2*X - 2 := by
  unfold D finalFactor twelfth octic
  ring

set_option maxHeartbeats 1000000 in
theorem division :
    output /ₘ D /ₘ D = V ∧ (output /ₘ D) %ₘ D = P ∧
    output %ₘ D = R ∧ D /ₘ V = W ∧ D %ₘ V = L := by
  have md : D.Monic := by rw [expanded]; monicity!
  have mv : V.Monic := by unfold V; monicity!
  have dd : D.degree = 12 := by rw [expanded]; compute_degree!
  have dv : V.degree = 8 := by unfold V; compute_degree!
  have h₁ := div_modByMonic_unique (P + D*V) R md (f := output)
    ⟨by unfold output lastGate D finalFactor twentieth twelfth octic P V R; ring,
     by rw [dd]; unfold R; compute_degree!⟩
  have h₂ := div_modByMonic_unique V P md (f := P + D*V)
    ⟨rfl, by rw [dd]; unfold P; compute_degree!⟩
  have h₃ := div_modByMonic_unique W L mv (f := D)
    ⟨by rw [expanded]; unfold L V W; ring, by rw [dv]; unfold L; compute_degree!⟩
  rw [h₁.1]
  exact ⟨h₂.1, h₂.2, h₁.2, h₃⟩

theorem actual :
    OrderedB.D z0 = D ∧ Y z0 0 (-2) = output := by
  have ho : oct z0 = octic := by
    norm_num [oct,lin2,z0,octic,map_ofNat]
    ring
  have ht : tw z0 = twelfth := by
    rw [tw,ho,twelfth]
    norm_num [lin4,lin2,z0,map_ofNat]
    left
    ring
  have hr : rightFactor z0 = finalFactor := by
    rw [rightFactor,ht,mix8,ho,finalFactor]
    norm_num [lin4,lin2,z0,map_ofNat]
    ring
  have h20 : twenty z0 0 (-2) = twentieth := by
    rw [twenty,ht,mix8,J,ho,twentieth]
    norm_num [lin4,lin2,z0,map_ofNat]
    ring
  constructor
  · rw [OrderedB.D,hr,D]
    norm_num [z0,map_ofNat]
    ring
  · rw [Y,last,hr,h20,low,addend,mix8,mix8,ht,ho,output,lastGate]
    norm_num [lin4,lin2,z0,map_ofNat]
    ring

end Example

theorem old_discrepancy :
    pivot z0 0 (-2) = -5 ∧ alpha z0 = 1 ∧ (P z0 0 (-2)).coeff 11 = -5 ∧
      e2 z0 0 (-2) = -2 ∧ e1 z0 0 (-2) = 3 := by
  obtain ⟨hD,hY⟩ := Example.actual
  obtain ⟨hv,hp,_,hw,hl⟩ := Example.division
  have ha : alpha z0 = 1 := by norm_num [alpha,z0]
  unfold e2 e1 pivot W L V P
  simp only [hD,hY,hv,hp,hw,hl,ha]
  norm_num [Example.V,Example.P,Example.L,Example.W,coeff_X_pow,coeff_X]

theorem on_slice : old z0 2 (-5) := by
  have he := freely z0 0 (-2) 2 (-3)
  obtain ⟨_,_,_,h₂,h₁⟩ := old_discrepancy
  rw [h₂,h₁] at he
  norm_num at he
  exact he

theorem two_points_distinct : target true ≠ target false := by
  have he := (raw_change z0 0 (-2) 2 (-3)).1
  norm_num at he
  intro h
  rw [target,target,slots,slots,centered_raw,centered_raw] at h
  have hh := congrFun h (22 : Fin 31)
  change (Y z0 2 (-5)).coeff 22 = (Y z0 0 (-2)).coeff 22 at hh
  linarith

end
end MultiplicationBudget.OrderedB
