import TiltCentral

namespace TiltChoice
open Matrix Finset
noncomputable section
open PeriodMotion

variable {Y : Table} {T : Idx → Table}

def agreesAt (Y : Table) (T : Idx → Table) (i : Idx) (r s : ℚ) : Prop :=
    ∃ C : Table, T 0 = Γ 1 * C ∧ r • Y + s • T i = (r • rot + s • (Γ i * rot)) * C

def centered (Y : Table) (T : Idx → Table) : Prop :=
    ∃ C : Table, T 0 = Γ 1 * C ∧ T 1 = (-Γ 0) * C ∧ Y = rot * C

def entire (Y : Table) (T : Idx → Table) :=
    ∃ z : ℚ, z ≠ 0 ∧ Y = z • rot ∧ ∀ i, T i = z • (Γ i * rot)

theorem agree {C : Table} (h : T 0 = Γ 1 * C) (hY : Y = rot * C)
    {i : Idx} {r s : ℚ} (hs : s ≠ 0) (hm : agreesAt Y T i r s) :
    T i = Γ i * rot * C := by
  obtain ⟨D,hd,ha⟩ := hm
  have hv : C = D := unique_ratio _ _ (h.symm.trans hd)
  subst D
  exact from_tilt r s hs (by rwa [← hY])

theorem one_per_axis (hy : Yᵀ = -Y) (ht : ∀ i, (T i)ᵀ = -(T i))
    (h0 : T 0 ≠ 0) (hc : centered Y T)
    (ha : ∀ i : Idx, 2 ≤ i.val → ∃ r s, s ≠ 0 ∧ agreesAt Y T i r s) :
    entire Y T := by
  obtain ⟨C,h,h1,hY⟩ := hc
  have hall (i : Idx) : T i = Γ i * rot * C := by
    by_cases hi : 2 ≤ i.val
    · obtain ⟨r,s,hs,hv⟩ := ha i hi
      exact agree h hY hs hv
    have hu : i = 0 ∨ i = 1 := by
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with h'|h'
      · exact Or.inl (Fin.ext h')
      · exact Or.inr (Fin.ext h')
    rcases hu with rfl|rfl
    · rwa [rightZero]
    · rwa [rightOne]
  have he : C = C 0 0 • (1 : Table) := by
    apply common_scalar
    · rwa [← hY]
    · intro i
      rw [← hall]
      exact ht i
  refine ⟨C 0 0,?_,?_,?_⟩
  · intro hh
    rw [h,he,hh,zero_smul,mul_zero] at h0
    exact h0 rfl
  · exact hY.trans ((congrArg (fun B => rot * B) he).trans (by rw [mul_smul_comm,mul_one]))
  · intro i
    exact (hall i).trans ((congrArg (fun B => Γ i * rot * B) he).trans
      (by rw [mul_smul_comm,mul_one]))

end
end TiltChoice
