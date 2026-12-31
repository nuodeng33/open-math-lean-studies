import TorelliFrame
noncomputable section
namespace Torelli
open LinearMap Module

variable {E H D C : Type*}
  [AddCommGroup E] [Module ℚ E] [AddCommGroup H] [Module ℚ H]
  [AddCommGroup D] [Module ℚ D] [AddCommGroup C] [Module ℚ C]

variable (s : Frame E H D C)

def Detects : Prop := ∀ a, s.res a = 0 → s.tau a = 0 → a = 0

theorem step_fixed (x : E) : s.g (stepMap s x) = stepMap s x :=
  sub_eq_zero.mp (no_second_change s x)

theorem move_pow (n : ℕ) (x : E) :
    (s.g ^ n) x = x + n • stepMap s x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_add,map_nsmul,step_fixed,add_smul,one_smul]
    change s.g x + n • (s.g x - x) = x + (n • (s.g x - x) + (s.g x - x))
    abel

theorem pow_fixed {n : ℕ} (hn : n ≠ 0) (x : E) :
    (s.g ^ n) x = x ↔ stepMap s x = 0 := by
  rw [move_pow,add_eq_left,← Nat.cast_smul_eq_nsmul ℚ,smul_eq_zero]
  simp [hn]

theorem fixed_value (h : Detects s) {n : ℕ} (hn : n ≠ 0) (x : E) :
    (s.g ^ n) x = x ↔ s.abs x = readout s (s.mark x) := by
  rw [pow_fixed s hn,change]
  exact ⟨fun hx => sub_eq_zero.mp (h _ (primitive_error s x) hx),
    fun hx => by rw [hx,sub_self,map_zero]⟩

theorem from_label (h : Detects s) {n : ℕ} (hn : n ≠ 0) (z : D) (a : H) :
    (∃ x, (s.g ^ n) x = x ∧ s.mark x = z ∧ s.abs x = a) ↔ a = readout s z := by
  constructor
  · rintro ⟨x,hx,rfl,rfl⟩
    exact (fixed_value s h hn x).mp hx
  · rintro rfl
    refine ⟨s.sectionMap z,(fixed_value s h hn _).mpr ?_,s.right z,rfl⟩
    rw [s.right]
    rfl

theorem failure (h : ¬ Detects s) (z : D) (n : ℕ) :
    ∃ x, (s.g ^ n) x = x ∧ s.mark x = z ∧ s.abs x ≠ readout s z := by
  unfold Detects at h
  push Not at h
  obtain ⟨a,ha,hb,hc⟩ := h
  obtain ⟨y,hy,hy'⟩ := s.primitive a ha
  have h0 : s.g y = y := sub_eq_zero.mp (by rw [s.old y hy,hy',hb])
  refine ⟨s.sectionMap z + y,?_,by rw [map_add,s.right,hy,add_zero],?_⟩
  · rw [move_pow]
    have hz : stepMap s (s.sectionMap z + y) = 0 := by
      change s.g (s.sectionMap z + y) - _ = 0
      rw [map_add,s.fixed,h0,LinearMap.id_apply,sub_self]
    rw [hz,smul_zero,add_zero]
  · rw [map_add,hy']
    exact fun h' => hc (add_eq_left.mp h')

end Torelli
