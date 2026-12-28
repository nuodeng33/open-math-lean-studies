module

public import LogRank.JetRankWitness

/-! A least-squares sketch pays for the generator energy and the preimage radius. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

open Compression
variable {X I H K L Y : Type} [Fintype X] [Fintype I] [Fintype H] [Fintype K] [Fintype L]

theorem generated_sketch (M : Matrix H I ℝ) (u : X → I → ℝ) (v : X → H → ℝ)
    {a b t : ℝ} (hm : Angle.mass M ≤ a) (hu : ∀ i, en (u i) ≤ b)
    (ht : 0 < t) (he : ∀ i, M *ᵥ u i = v i) :
    Sketch v (a/t) (t*b) := by
  classical
  obtain ⟨P,hp⟩ := shrink_exists M ht
  refine ⟨P,?_,?_⟩
  · rw [le_div_iff₀ ht,mul_comm]
    have hh := hp.left_mass (1 : Matrix H H ℝ)
    rw [Matrix.one_mul,Matrix.one_mul] at hh
    exact hh.trans hm
  have hh (i : X) : en (v i - P *ᵥ v i) ≤ t*b := by
    have h := hp.approx (v i) (u i)
    rw [he,sub_self,show en (0 : H → ℝ) = 0 from zero_dotProduct _,zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hu i) ht.le)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => hh i)

def rankPrice (r n : ℕ) : ℝ := 2 * (r:ℝ)^2 * (n:ℝ)^4

variable {V : Finset Y} {Q : Matrix K (H × L) ℝ} {n r : ℕ}

theorem witness_sketch (C : CrossWitness Q ((n:ℝ)^64) (n:ℝ)⁻¹ V)
    (hn : 0 < n) (hr : Angle.mass Q ≤ r) (g : ℕ) :
    Sketch (sideBySide C.v C.w g) (rankPrice r n ^ g) (1/2^g) := by
  have hm : Angle.mass (jointShape Q g) ≤ ((r:ℝ)^2)^g := by
    rw [jointShape_mass]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (Angle.mass_nn Q) hr 2) _
  have hh := generated_sketch _ _ _ hm (jointCode_energy C g)
    (by positivity : 0 < ((2 * (n:ℝ)^4)^g)⁻¹) (jointCode_apply C g)
  have hd : ((r:ℝ)^2)^g / ((2 * (n:ℝ)^4)^g)⁻¹ = rankPrice r n ^ g := by
    rw [div_inv_eq_mul,← mul_pow,rankPrice]
    congr 1
    ring
  have he : ((2 * (n:ℝ)^4)^g)⁻¹ * ((n:ℝ)^4)^g = 1/2^g := by
    rw [mul_pow]
    field_simp
  rwa [hd,he] at hh

end LogRank.Jet
