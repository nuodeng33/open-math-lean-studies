module

public import StructureCompetition.BinaryForms.Radial

/-! Equally spaced line samples determine the even radial power sum by finite interpolation. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real
variable {N n d : ℕ}

def step (N : ℕ) := π/(N:ℝ)
def sample (N j : ℕ) := (j+1:ℝ)*step N-π/2
def mesh (N : ℕ) := (Finset.range N).image (sample N)

theorem step_positive (h : 0<N) : 0<step N := by unfold step; positivity

theorem turns (h : 0<N) : (N:ℝ)*step N=π :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h.ne')

theorem sample_monotone (h : 0<N) : StrictMono (sample N) := by
  intro i j hij
  unfold sample
  have h₁ := step_positive h
  have h₂ : (i:ℝ) < (j:ℝ) := Nat.cast_lt.mpr hij
  linarith only [mul_lt_mul_of_pos_right h₂ h₁]

theorem sample_mem {j : ℕ} (hj : j<N) : sample N j ∈ period := by
  have h : 0<N := Nat.zero_lt_of_lt hj
  have h₀ := step_positive h
  have hl : 0<((j:ℝ)+1)*step N := by positivity
  have hu := mul_le_mul_of_nonneg_right
    (show (j:ℝ)+1≤N by exact_mod_cast hj) h₀.le
  rw [turns h] at hu
  unfold sample
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

theorem mesh_mem (N : ℕ) : ∀ s∈mesh N, s∈period := by
  intro s hs
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
  exact sample_mem (Finset.mem_range.mp hi)

theorem mesh_card (h : 0<N) : (mesh N).card=N := by
  rw [mesh,Finset.card_image_of_injective _ (sample_monotone h).injective,Finset.card_range]

def sampleSum (n N : ℕ) :=
  ∑ j ∈ Finset.range N, atom (2*n) (cos (sample N j)) (sin (sample N j))

theorem sampleSum_form (n N : ℕ) : Form (2*n) (sampleSum n N) :=
  natDegree_sum_le_of_forall_le _ _ (fun _ _ => atom_form _ _ _)

theorem sampleSum_trace (n N : ℕ) (t : ℝ) :
    traceForm (2*n) (sampleSum n N) t=∑ j ∈ Finset.range N, cos (t-sample N j)^(2*n) := by
  rw [sampleSum,trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [traceForm,hom_atom,cos_sub,mul_comm (cos t),mul_comm (sin t)]

theorem sample_step (h : 0<N) (n : ℕ) (t : ℝ) :
    traceForm (2*n) (sampleSum n N) (t+step N)=traceForm (2*n) (sampleSum n N) t := by
  let f j := cos (t+step N-sample N j)^(2*n)
  have h₀ : f 0=f N := by
    have he : t+step N-sample N N=t+step N-sample N 0-π := by
      unfold sample
      push_cast
      linarith only [turns h]
    unfold f
    rw [he,cos_sub_pi,pow_mul,pow_mul,neg_sq]
  have h₁ (j) : f (j+1)=cos (t-sample N j)^(2*n) := by
    have he : t+step N-sample N (j+1)=t-sample N j := by unfold sample;push_cast;ring
    simp only [f,he]
  have ht := (Finset.sum_range_succ f N).symm.trans (Finset.sum_range_succ' f N)
  rw [h₀] at ht
  rw [sampleSum_trace,sampleSum_trace]
  simp_rw [h₁] at ht
  exact add_right_cancel ht

def moment (n N : ℕ) := traceForm (2*n) (sampleSum n N) (sample N 0)

theorem sample_moment (h : 0<N) (n j : ℕ) :
    traceForm (2*n) (sampleSum n N) (sample N j)=moment n N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show sample N (j+1) = sample N j + step N by unfold sample;push_cast;ring,
      sample_step h,ih]

theorem sample_identity (h : 2*n<N) : sampleSum n N=moment n N • radial n := by
  have hp := Nat.zero_lt_of_lt h
  apply overdetermined (mesh_mem N) (by rw [mesh_card hp];exact h)
    (sampleSum_form n N) ((radial_form n).scale _)
  intro s hs
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
  rw [trace_scale,sample_moment hp,radial_trace,mul_one]

end
end StructureCompetition.BinaryForms
