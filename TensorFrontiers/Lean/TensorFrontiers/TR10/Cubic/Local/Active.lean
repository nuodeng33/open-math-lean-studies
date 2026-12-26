module

public import TensorFrontiers.TR10.Cubic.Local.Leading

/-! An outside row is controlled by the limiting tensor or carries a single distinguished direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
  {σ : Place R} {T : Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ}

open scoped Matrix
variable [DecidableEq ι] [DecidableEq κ]
  {i : ι} {A : κ → ℂ} {s : Run σ T p c} {C : Chart p c i A}

def Quiet (X : Center s C) : Prop := ∀ t ∉ C.S, s.ε ∣ X.f t

structure Active (X : Center s C) where
  d : R
  u : κ → R
  nonzero : ∃ t ∉ C.S, A t ≠ 0
  nz : d ≠ 0
  van : σ.res d = 0
  large : ¬ s.ε ∣ d
  outside : ∀ t ∉ C.S, X.f t = d * u t
  residue : ∀ t ∉ C.S, σ.res (u t) = A t

variable [IsDomain R]

theorem Center.dichotomy (X : Center s C) : Quiet X ∨ Nonempty (Active X) := by
  let S := C.Sᶜ
  rcases leading σ (cut S X.f) s.ε 1 with h|⟨r,v,hv,hn,hu⟩
  · left
    intro t ht
    have hts : t ∈ S := Finset.mem_compl.mpr ht
    simpa [cut,hts] using h t
  right
  rw [one_mul] at hn
  have hr : r ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have hout (t) (ht : t ∉ C.S) : X.f t = r * v t := by
    have hts : t ∈ S := Finset.mem_compl.mpr ht
    simpa [cut,hts] using congrFun hv t
  obtain ⟨b,hb⟩ := X.leading_term hr hn hout
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hu
  change σ.res (v t) ≠ 0 at ht
  have hto : t ∉ C.S := by
    intro hc
    have hts : t ∉ S := by simpa [S] using hc
    have hz : r * v t = 0 := by simpa [cut,hts] using (congrFun hv t).symm
    exact ht (by rw [(mul_eq_zero.mp hz).resolve_left hr,map_zero])
  have hr0 : σ.res r = 0 := by
    have hx := at_red X.row t
    rw [hout _ hto,map_mul,not_ne_iff.mp (mt (C.support t).mpr hto)] at hx
    exact (mul_eq_zero.mp hx).resolve_right ht

  have hne : b ≠ 0 := by rintro rfl;exact ht (by rw [hb _ hto,zero_mul])
  have hl : σ.lift b * σ.lift b⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hne,map_one]
  have hn' : ¬s.ε ∣ r * σ.lift b := fun h => hn
    (by simpa [mul_assoc,hl] using dvd_mul_of_dvd_left h (σ.lift b⁻¹))
  refine ⟨r * σ.lift b,σ.lift b⁻¹ • v,?_,?_,?_,hn',?_,?_⟩
  · exact ⟨t,hto,fun hz => ht (by rw [hb _ hto, hz,mul_zero])⟩
  · intro h
    exact hn' (by rw [h];exact dvd_zero _)
  · rw [map_mul,hr0,zero_mul]
  · intro j hj
    rw [hout j hj,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_assoc r _ _,hl,mul_one]
  intro j hj
  rw [Pi.smul_apply,smul_eq_mul,map_mul,σ.res_lift,hb j hj,← mul_assoc,inv_mul_cancel₀ hne,one_mul]

theorem Center.quiet_of_zero {D : Chart p c i 0} (X : Center s D) : Quiet X := by
  rcases X.dichotomy with h|a
  · exact h
  obtain ⟨t,_,ht⟩ := (Classical.choice a).nonzero
  exact (ht rfl).elim

omit [IsDomain R] in
theorem Active.divides {X : Center s C} (a : Active X) :
    a.d ∣ s.ε := (σ.comparable _ _).resolve_right a.large

omit [IsDomain R] in
theorem Active.factors {X : Center s C} (a : Active X) :
    ∀ t ∉ C.S, a.d ∣ X.f t := fun t ht => ⟨a.u t,a.outside t ht⟩

end TensorFrontiers.TR10.Cubic.Local
