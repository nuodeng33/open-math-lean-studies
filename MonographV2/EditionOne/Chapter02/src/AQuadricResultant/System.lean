module

public import AQuadric.Chart
public import AQuadricResultant.ConcreteEval
public import AQuadricResultant.Recovery

/-! Exact recovery of the four original high residual rows on the chart c(l) ≠ 0. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric.Input
open Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K] (d : Input K)

theorem pencil_f_eval (u l : K) (hu : u ≠ 0) :
    (d.resultantPencil.f.eval (C u)).eval l = d.fx u l := by
  exact d.pencil_f_raw u l hu

theorem pencil_g_eval (u l : K) (hu : u ≠ 0) :
    (d.resultantPencil.g.eval (C u)).eval l = d.fy u l/2 := by
  rw [d.pencil_g_raw u l hu]
  unfold fy rl wChart
  ring

theorem pencil_common_iff (u l : K) (hu : u ≠ 0) :
    d.resultantPencil.common l u ↔ d.fx u l = 0 ∧ d.fy u l = 0 := by
  rw [AResultant.Pencil.common, d.pencil_f_eval u l hu, d.pencil_g_eval u l hu]
  simp [div_eq_zero_iff]

theorem system_iff_common {u w l g : K} (hk : d.κ ≠ 0) (hu : u ≠ 0) :
    d.system ⟨u,w,l,g⟩ ↔ w = d.wChart u l ∧ g = d.multiplier u l ∧
      d.resultantPencil.common l u := by
  rw [d.chart_system hk hu g, d.pencil_common_iff u l hu]

theorem system_u_ne_zero (hk : d.κ ≠ 0) (x : Point K)
    (hs : d.system x) (hc : d.conic x.l ≠ 0) : x.u ≠ 0 := by
  intro hu
  have h := ((d.high_system x hk).mpr hs).1
  have h' : d.conic x.l = 0 := by
    simpa [E0, constraint, hu] using h
  exact hc h'

/-- The recovery hypotheses verified for the same four residual rows, without low-row claims. -/
def resultantRecovery (hk : d.κ ≠ 0) : AQuadricResultant.Recovery K where
  pencil := d.resultantPencil
  system := d.system
  openAt := fun l => d.conic l ≠ 0
  wChart := d.wChart
  multiplier := d.multiplier
  k_ne_zero := hk
  open_iff := d.conic_ne_iff
  force_u := d.system_u_ne_zero hk
  recover := fun _ _ _ _ hu => d.system_iff_common hk hu

/-- Only the chart away from c(l)=0. No assertion is made here about the omitted fibers. -/
def openSystemSolutions := {x : Point K // d.system x ∧ d.conic x.l ≠ 0}

def openSystemEquiv (hk : d.κ ≠ 0) :
    d.openSystemSolutions ≃ d.resultantPencil.chartSolutions :=
  (d.resultantRecovery hk).openEquiv

/-- Exact conditional 22 on the actual four residual rows, restricted away from c(l)=0.
The hypotheses are not asserted to hold on all labels or on a nonempty generic set. -/
theorem card_openSystemSolutions [IsAlgClosed K] (hk : d.κ ≠ 0) (ht : d.T ≠ 0)
    (ha : d.axis ≠ 0) (hd : d.disc ≠ 0)
    (hQc : IsCoprime d.resultantPencil.Q d.resultantPencil.c)
    (hsep : d.resultantPencil.Q.Separable) (hdeg : d.resultantPencil.Q.natDegree = 22) :
    Nat.card d.openSystemSolutions = 22 :=
  (d.resultantRecovery hk).card_openSolutions (d.pencil_bounds ht) (d.pencil_c_coprime hd)
    ha hQc hsep hdeg

end
end MultiplicationBudget.AQuadric.Input
