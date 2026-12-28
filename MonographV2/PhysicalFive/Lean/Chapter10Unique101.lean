import Chapter10Reading101

/-! The root 52 has only one lift modulo 101³. Cancellation in every
coefficient row is independent of the chosen integer representative. -/
namespace StructureCompetition.Physical45.CompensationRoots.Check101
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

private theorem cancel_factor {u f k : ℤ} (hf : f = 6+101*k)
    (h : (101:ℤ)^3 ∣ u*f) : (101:ℤ)^3 ∣ u := by
  let a := 1+17*k
  let b := 17*(1-101*a+(101*a)^2)
  have eq : f*b = 1 + (101:ℤ)^3 * a^3 := by
    rw [hf]
    unfold b a
    ring
  obtain ⟨d,hd⟩ := h
  refine ⟨d*b-u*a^3,?_⟩
  linear_combination b*hd-u*eq

theorem unique_lift (t : ℤ) (ht : (101:ℤ) ∣ t-52)
    (hp : (101:ℤ)^3 ∣ poly t) : (101:ℤ)^3 ∣ t-lift := by
  let f := 68474599*(t^2+t*lift+lift^2)+43209863*(t+lift)+58644168
  have eq : (t-lift)*f = poly t-poly lift := by unfold f poly; ring
  obtain ⟨k,hk⟩ := ht
  have t₀ : t = 52+101*k := by linarith only [hk]
  let b := 675337444054197608 + 68474599*k*(104+101*k+lift) + 43209863*k
  have hf : f = 6+101*b := by unfold f b lift; rw [t₀]; ring
  apply cancel_factor hf
  rw [eq]
  exact dvd_sub hp (Int.dvd_iff_emod_eq_zero.mpr simple_lift.2.1)

theorem cancellation_on_branch {q : Row} {j : ℕ} {s : ℤ} (h : Cancels q j s)
    (t : ℤ) (ht : (101:ℤ) ∣ t-52) (hp : (101:ℤ)^3 ∣ poly t) :
    (101:ℤ)^(j+1) ∣ q.n t - q.d*s := by
  obtain ⟨u,hu⟩ := unique_lift t ht hp
  have e : t = lift + 101^3*u := by linarith only [hu]
  rw [e]
  exact any_representative h u

#print axioms unique_lift
#print axioms cancellation_on_branch
end StructureCompetition.Physical45.CompensationRoots.Check101
