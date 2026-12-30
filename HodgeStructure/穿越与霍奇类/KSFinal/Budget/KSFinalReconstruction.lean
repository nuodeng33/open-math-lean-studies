import KSFinalFourPackets

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}


variable {A : Type*} [CommRing A] [Algebra ℚ A]

namespace Readings
variable (r : Readings A)

theorem expansion (d h : ℚ) (f : A →ₗ[ℚ] ℚ) :
    r.reading d h f =
      f 1 • P d + (2*h) • (∑ i, f (r.coeff i) • leftAxis d i) +
      h^2 • (f (r.S d) • P d + (2:ℚ) • ∑ i, f (r.coeff i) • rightAxis d i) +
      h^3 • r.tail d f h := by
  rw [by_parts,tail]
  simp only [ac,bc,ae,be,add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum]
  module

def high (d h : ℚ) : QMat := r.centre (r.S d) • P d + h • r.tail d r.centre h

theorem centre_read (d h : ℚ) : r.reading d h r.centre = P d + h^2 • r.high d h := by
  rw [expansion,high]
  simp only [centre_one,centre_zero,one_smul,zero_smul,Finset.sum_const_zero,smul_zero,
    add_zero]
  module

theorem continuous_high (d : ℚ) : Continuous (r.high d) := by
  have hh := r.continuous_tail d r.centre
  exact continuous_const.add (continuous_id.smul hh)

def rest (d : ℚ) (i : Fin 3) (h : ℚ) :=
  (2:ℚ)⁻¹ • (r.tail d (r.get i) h - (h*r.get i (r.S d)) • r.high d h)

theorem continuous_rest (d : ℚ) (i : Fin 3) : Continuous (r.rest d i) := by
  have hh := r.continuous_tail d (r.get i)
  have ht := r.continuous_high d
  unfold rest
  fun_prop

theorem signal_read (d h : ℚ) (i : Fin 3) (hi : r.separate i) :
    r.reading d h (r.get i) - (h^2*r.get i (r.S d)) • r.reading d h r.centre =
    (2*h) • (leftAxis d i + h • rightAxis d i + h^2 • r.rest d i h) := by
  rw [expansion,centre_read,rest]
  simp only [get_zero,show ∀ j, r.get i (r.coeff j) = if i=j then 1 else 0 from hi,ite_smul,zero_smul,one_smul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,zero_add]
  module

def generated (d h : ℚ) := sInf {R : Submodule ℚ QMat |
  closed R ∧ ∀ f, r.reading d h f ∈ R}

theorem generated_le (d h : ℚ) (R : Submodule ℚ QMat)
    (hr : closed R) (hm : ∀ f, r.reading d h f∈R) : r.generated d h ≤ R :=
  sInf_le (show R ∈ {R : Submodule ℚ QMat | closed R ∧ ∀ f, r.reading d h f ∈ R}
     from ⟨hr,hm⟩)

theorem generated_closed (d h : ℚ) : closed (r.generated d h) := by
  intro x hx y hy
  simp only [generated,Submodule.mem_sInf,Set.mem_ofPred_eq] at hx hy ⊢
  intro R hR
  exact hR.1 _ (hx R hR) _ (hy R hR)

theorem in_generated (d h : ℚ) (f : A →ₗ[ℚ] ℚ) : r.reading d h f ∈ r.generated d h :=
  Submodule.mem_sInf.mpr fun _ hh => hh.2 f

theorem first_attainable (d : ℚ) : P d ∈ attainable (r.generated d) := by
  refine ⟨fun h => P d+h^2 • r.high d h,?_,by simp,?_⟩
  · exact continuous_const.add ((continuous_id.pow 2).smul (r.continuous_high d))
  · intro t _
    dsimp only
    rw [← centre_read]
    exact r.in_generated _ _ _

theorem jet_exists (d : ℚ) (i : Fin 3) (hi : r.separate i) :
    jet (r.generated d) (leftAxis d i) (rightAxis d i) := by
  refine ⟨r.rest d i,r.continuous_rest d i,?_⟩
  intro h hh
  apply undo_scale _ _ _ (mul_ne_zero (by norm_num : (2:ℚ)≠0) hh)
  rw [← signal_read _ _ _ _ hi]
  exact (r.generated d h).sub_mem (r.in_generated _ _ _)
    ((r.generated d h).smul_mem _ (r.in_generated _ _ _))

/-- The same rational parameter works for the full generated Lie space.
    No dependency on the later tensor order is introduced. -/
theorem all_small (hd : 0 < d) (ha : ∀ i, r.separate i) :
    ∀ᶠ h in 𝓝 (0:ℚ), h≠0 → r.generated d h = rotations d :=
  from_two_layers hd (r.generated d) (r.generated_closed d)
    (fun t => r.generated_le d t (rotations d) (rotations_closed d) (r.reading_rotation d t))
    (r.first_attainable d) (fun k => r.jet_exists d k (ha k))

end Readings

end Budget
end
end KSFinal
