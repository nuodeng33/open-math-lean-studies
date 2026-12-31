import TorelliSize
noncomputable section
namespace Torelli
open LinearMap Module

variable {E H D C : Type*}
  [AddCommGroup E] [Module ℚ E] [AddCommGroup H] [Module ℚ H]
  [AddCommGroup D] [Module ℚ D] [AddCommGroup C] [Module ℚ C]

variable (s : Frame E H D C)

def Reads (f : H →ₗ[ℚ] ℚ) (v : E) : Prop :=
  ∀ p, s.res p = 0 → s.tau p = f p • v

variable {f : H →ₗ[ℚ] ℚ} {v : E}

theorem records (h : Reads s f v) (x : E) (hx : s.abs x = 0) :
    stepMap s x = -(f (readout s (s.mark x))) • v := by
  rw [change,h _ (primitive_error s x),hx,zero_sub,map_neg]

theorem positions (h : Reads s f v) (hv : v ≠ 0)
    {n : ℕ} (hn : n ≠ 0) (x : E) (hx : s.abs x = 0) :
    (s.g ^ n) x = x ↔ f (readout s (s.mark x)) = 0 := by
  rw [pow_fixed s hn,records s h x hx]
  simp [smul_eq_zero,hv]

theorem sees_none (h : Reads s f v) (hv : v ≠ 0) :
    (∀ x : E, s.abs x = 0 → s.g x = x) ↔
    LinearMap.range (sensed s) ≤ LinearMap.ker f := by
  rw [fixes_iff]
  constructor
  · rintro u _ ⟨z,rfl⟩
    have ht := u z
    rw [h _ (projects s z)] at ht
    exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp ht).resolve_right hv)
  · intro hh z
    have hf := LinearMap.mem_ker.mp (hh (LinearMap.mem_range_self (sensed s) z))
    rw [h _ (projects s z),hf,zero_smul]

theorem sees_one (h : Reads s f v) (hv : v ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (∃ x : E, s.abs x = 0 ∧ (s.g ^ n) x ≠ x) ↔
    (∃ z : LinearMap.ker s.j, f (sensed s z) ≠ 0) := by
  constructor
  · rintro ⟨x,hx,hnx⟩
    exact ⟨⟨s.mark x,zero_label s x hx⟩,mt (positions s h hv hn x hx).mpr hnx⟩
  · rintro ⟨z,hz⟩
    obtain ⟨x,hx,he⟩ := cancel_abs s z
    refine ⟨x,hx,fun hh => ?_⟩
    have u := (positions s h hv hn x hx).mp hh
    rw [he,map_neg,map_neg,neg_eq_zero] at u
    exact hz u

theorem action_detects (h : Reads s f v) (hv : v ≠ 0) :
    (∃ x : E, s.mark x = 0 ∧ s.g x ≠ x) ↔
    ∃ a, s.res a = 0 ∧ f a ≠ 0 := by
  constructor
  · rintro ⟨x,hx,hm⟩
    have ha : s.res (s.abs x) = 0 := by rw [s.commute,hx,map_zero]
    refine ⟨s.abs x,ha,fun h0 => hm (sub_eq_zero.mp ?_)⟩
    rw [s.old x hx,h _ ha,h0,zero_smul]
  · rintro ⟨a,ha,he⟩
    obtain ⟨x,hx,hp⟩ := s.primitive _ ha
    refine ⟨x,hx,fun hh => ?_⟩
    have hz := s.old x hx
    rw [hh,sub_self,hp,h _ ha] at hz
    exact he ((smul_eq_zero.mp hz.symm).resolve_right hv)

end Torelli
