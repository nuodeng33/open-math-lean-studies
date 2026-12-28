module

public import AQuadricResultant.SampleRows
public import AQuadric.Conic
public import AResultantSample.SampleBridge
public import AResultantSample.SampleAxes

/-! The original four residual equations at the concrete exact sample have exactly
22 solutions over an algebraically closed characteristic-zero field. This is a sample,
not a theorem about the generic parameter set or the three remaining low rows. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricResultant.SampleInput
open AQuadric Polynomial
open scoped Classical
noncomputable section

variable (K : Type*) [Field K] [CharZero K]

theorem sample_pencil_actual_eq :
    (sampleInput K).resultantPencil = AResultant.SampleBridge.sample K := by
  rw [pencil_eq]
  simp [expectedSample, AResultant.SampleBridge.sample, AResultant.SampleCertificate.c0, add_comm]

theorem sample_general : (sampleInput K).General := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [sampleInput]
  · rw [T]; norm_num
  · rw [p]; norm_num
  · rw [q]; norm_num
  · rw [p,q,T]; norm_num
  · norm_num [sampleInput]
  · rw [disc]; norm_num

theorem sample_actual_conditions :
    (sampleInput K).resultantPencil.Q.natDegree = 22 ∧
    IsCoprime (sampleInput K).resultantPencil.Q (sampleInput K).resultantPencil.c ∧
    (sampleInput K).resultantPencil.Q.Separable := by
  rw [sample_pencil_actual_eq]
  exact AResultant.SampleBridge.sample_conditions K

theorem sample_open_all (x : Point K) (hs : (sampleInput K).system x) :
    (sampleInput K).conic x.l ≠ 0 :=
  sample_open_of_axis_impossible K
    (fun l w h0 h1 h2 => AResultant.SampleAxes.u_axis_impossible l w h0 h1 h2)
    (fun l u h0 h1 h2 => AResultant.SampleAxes.w_axis_impossible l u h0 h1 h2) x hs

theorem sample_system22 [IsAlgClosed K] :
    Nat.card {x : Point K // (sampleInput K).system x} = 22 := by
  calc
    Nat.card {x : Point K // (sampleInput K).system x} =
      Nat.card (sampleInput K).openSystemSolutions :=
        Nat.card_congr (allOpenEquiv K (sample_open_all K))
    _ = Nat.card (sampleInput K).resultantPencil.chartSolutions :=
      Nat.card_congr ((sampleInput K).openSystemEquiv (by norm_num [sampleInput]))
    _ = 22 := by
      rw [sample_pencil_actual_eq]
      exact AResultant.SampleBridge.sample_chart22 K

end
end MultiplicationBudget.AQuadricResultant.SampleInput
