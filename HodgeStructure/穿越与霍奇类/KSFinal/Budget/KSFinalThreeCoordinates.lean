import KSFinalShort

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}


def enough₃ (A : Type*) [AddCommGroup A] [Module ℚ A] : Prop :=
  FiniteDimensional ℚ A → 3 ≤ Module.finrank ℚ A

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem three_readings [Nontrivial A] (h : enough₃ A) :
    ∃ r : Readings A, r.coeff 2=0 ∧ ∀ j, j≠2 → r.separate j := by
  obtain ⟨c,b,f,h1,h2,h3,h4⟩ := coordinate_data (m:=2) h
  refine ⟨⟨![c 0,c 1,0],b,![f 0,f 1,0],h1,?_,?_⟩,rfl,?_⟩
  · intro i
    fin_cases i <;> simp [h2]
  · intro i
    fin_cases i <;> simp [h3]
  · intro i hi j
    change ![f 0,f 1,0] i (![c 0,c 1,0] j) = _
    fin_cases i <;> fin_cases j <;> simp_all

namespace Readings
variable (r : Readings A)

theorem short_reading (d h : ℚ) (f : A →ₗ[ℚ] ℚ) (hz : r.coeff 2=0) :
    r.reading d h f ∈ rotationsOn d short := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  by_cases hi : i=3
  · subst i
    have hx : r.xcoef d h 3 = 0 := by
      change (2*h) • r.coeff 2 = 0
      rw [hz,smul_zero]
    rw [hx,zero_mul,map_zero,zero_smul]
    exact (rotationsOn d short).zero_mem
  by_cases hj : j=3
  · subst j
    have hy : r.ycoef h 3 = 0 := by
      change (2*h^2) • r.coeff 2 = 0
      rw [hz,smul_zero]
    rw [hy,mul_zero,map_zero,zero_smul]
    exact (rotationsOn d short).zero_mem
  have ha : ia i∈short := by fin_cases i <;> first | decide | contradiction
  have hb : ib j∈short := by fin_cases j <;> first | decide | contradiction
  exact (rotationsOn d short).smul_mem _ (in_rot_on _ _ _ ha hb (ia_ne_ib i j))

theorem six_small (hd : 0<d) (hz : r.coeff 2=0) (ha : ∀ i, i≠2 → r.separate i) :
    ∀ᶠ h in 𝓝 (0:ℚ), h≠0 → r.generated d h = rotationsOn d short :=
  six_layers hd (r.generated d) (r.generated_closed d)
    (fun t => r.generated_le d t _ (rotations_on_closed d short)
      (fun f => r.short_reading d t f hz))
    (r.first_attainable d) (fun k hk => r.jet_exists d k (ha k hk))

end Readings

end Budget
end
end KSFinal
