import KSFinalGChart

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}

variable {A : Type*} [CommRing A] [Algebra ℚ A]
namespace Chart
variable (t : Chart m A) (s : Shape m r)


def high (h : ℚ) := t.centre (t.S s) • s.P + h • t.tail s t.centre h

theorem centre_read (h : ℚ) : t.reading s h t.centre = s.P + h^2 • t.high s h := by
  rw [expansion,high]
  simp only [centre_one,centre_zero,one_smul,zero_smul,Finset.sum_const_zero,smul_zero,
    add_zero]
  module

theorem continuous_high : Continuous (t.high s) := by
  have hh := t.continuous_tail s t.centre
  exact continuous_const.add (continuous_id.smul hh)

def rest (i : Fin m) (h : ℚ) :=
  (2:ℚ)⁻¹ • (t.tail s (t.get i) h - (h*t.get i (t.S s)) • t.high s h)

theorem continuous_rest (i : Fin m) : Continuous (t.rest s i) := by
  have hh := t.continuous_tail s (t.get i)
  have ht := t.continuous_high s
  unfold rest
  fun_prop

def stepY (i : Fin m) := ∑ j, (if i=s.buddy j then (1:ℚ) else 0) • s.Y j

theorem next_buddy (j : Fin r) : stepY s (s.buddy j) = s.Y j := by
  simp only [stepY,s.buddy_injective.eq_iff,ite_smul,zero_smul,one_smul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

theorem signal_read (h : ℚ) (i : Fin m) :
    t.reading s h (t.get i) - (h^2*t.get i (t.S s)) • t.reading s h t.centre =
    (2*h) • (s.X i + h • stepY s i + h^2 • t.rest s i h) := by
  rw [expansion,centre_read,rest,stepY]
  simp only [get_zero,get_value,ite_smul,zero_smul,one_smul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,zero_add]
  module

def generated (h : ℚ) := sInf {R : Submodule ℚ (Mat m r ℚ) |
  closed R ∧ ∀ f, t.reading s h f ∈ R}

theorem generated_le (h : ℚ) (R : Submodule ℚ (Mat m r ℚ))
    (hr : closed R) (hm : ∀ f, t.reading s h f∈R) : t.generated s h ≤ R :=
  sInf_le (show R ∈ {R : Submodule ℚ (Mat m r ℚ) | closed R ∧ ∀ f, t.reading s h f ∈ R}
     from ⟨hr,hm⟩)

theorem generated_closed (h : ℚ) : closed (t.generated s h) := by
  intro x hx y hy
  simp only [generated,Submodule.mem_sInf,Set.mem_ofPred_eq] at hx hy ⊢
  intro R hR
  exact hR.1 _ (hx R hR) _ (hy R hR)

theorem in_generated (h : ℚ) (f : A →ₗ[ℚ] ℚ) : t.reading s h f ∈ t.generated s h :=
  Submodule.mem_sInf.mpr fun _ hh => hh.2 f

theorem first_jet : jet (t.generated s) s.P 0 := by
  refine ⟨t.high s,t.continuous_high s,?_⟩
  intro u _
  rw [smul_zero,add_zero,← centre_read]
  exact t.in_generated _ _ _

theorem jet_exists (i : Fin m) : jet (t.generated s) (s.X i) (stepY s i) := by
  refine ⟨t.rest s i,t.continuous_rest s i,?_⟩
  intro h hh
  apply undo_scale _ _ _ (mul_ne_zero (by norm_num : (2:ℚ)≠0) hh)
  rw [← signal_read]
  exact (t.generated s h).sub_mem (t.in_generated _ _ _)
    ((t.generated s h).smul_mem _ (t.in_generated _ _ _))

theorem all_small : ∀ᶠ h in 𝓝 (0:ℚ), h≠0 → t.generated s h = s.rotations := by
  refine s.layers (t.generated_closed s)
    (fun u => t.generated_le s u _ s.rotations_closed (t.reading_rotation s u))
    (t.first_jet s) (fun i => (t.jet_exists s i).position) ?_
  intro j
  rw [← next_buddy s j]
  exact t.jet_exists s _

end Chart

end Standard
end
end KSFinal
