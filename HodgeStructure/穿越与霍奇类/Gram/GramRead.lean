import GramPlace

open Polynomial TraceCost
open Matrix (trace)
open scoped Classical
noncomputable section
namespace BoundaryGram

open Matrix

variable {K : Type} [Field K] {Z : Type} [Fintype Z]

variable [CharZero K]

/-- A normalized reading is defined solely by clearing the actual trace
and evaluating its numerator at u=0. There is no dot product in the test. -/
def IsRead (q : ℕ) (x y : Z → K) (θ b : K) : Prop :=
  let J := (sample q x y θ).project
  ∃ c : J.R, J.loc c = (J.loc J.u)^(2*q-1) * trace (J.loc.mapMatrix J.B * J.P) ∧
    J.bd c = (TraceCost.scalar q).leadingCoeff • (J.t^q * J.base b)

theorem read_iff {q : ℕ} (hq : 0 < q) (x y : Z → K) (θ b : K) :
    IsRead q x y θ b ↔ b = (θ + x ⬝ᵥ y)^q := by
  let J := (sample q x y θ).project
  have val : trace ((start x y * direction Z θ)^q) = (θ+x ⬝ᵥ y)^q := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [hn]
    exact small_trace x y θ n
  constructor
  · rintro ⟨c,hc,hb⟩
    have hu : J.loc c = (J.loc J.u)^((2*q-1)*1)*trace (J.loc.mapMatrix J.B * J.P) := by
      rw [mul_one]
      exact hc
    have ha := J.boundary hq (by decide) (orth x y) hu
    rw [val] at ha
    have he : (TraceCost.scalar q).leadingCoeff • (J.t^q * J.base b) =
        (TraceCost.scalar q).leadingCoeff • (J.t^q * J.base ((θ+x ⬝ᵥ y)^q)) :=
      hb.symm.trans ha
    by_contra hn
    have hs := field_action J.base (sub_ne_zero.mpr hn) J.alive
    rw [map_sub,mul_sub] at hs
    exact smul_ne_zero (scalar_lead hq) hs (by rw [smul_sub,he,sub_self])
  · intro he
    obtain ⟨c,hc⟩ := J.upper hq
    have ha := J.boundary hq (by decide) (orth x y) hc
    rw [val,← he] at ha
    rw [mul_one] at hc
    exact ⟨c,hc,ha⟩

theorem unique_read {q : ℕ} (hq : 0 < q) (x y : Z → K) (θ : K) :
    ∃! b, IsRead q x y θ b :=
  ⟨_,(read_iff hq x y θ _).mpr rfl,fun _ h => (read_iff hq x y θ _).mp h⟩

/-- The chosen readout uses a genuine numerator from the localized matrix. -/
def reading (j : ℕ) (x y : Z → K) (θ : K) :=
  (unique_read (Nat.succ_pos j) x y θ).choose

theorem reading_spec (j : ℕ) (x y : Z → K) (θ : K) :
    IsRead (j+1) x y θ (reading j x y θ) :=
  (unique_read (Nat.succ_pos j) x y θ).choose_spec.1

theorem reading_eq (j : ℕ) (x y : Z → K) (θ : K) :
    reading j x y θ = (θ+x ⬝ᵥ y)^(j+1) :=
  (read_iff (Nat.succ_pos j) x y θ _).mp (reading_spec _ _ _ _)

theorem exact_pole {q : ℕ} (hq : 0 < q) (x y : Z → K) (θ : K)
    (h : θ + x ⬝ᵥ y ≠ 0) :
    IsLeast {b : ℕ | (sample q x y θ).clears b} (2*q-1) := by
  have hs : trace ((start x y * direction Z θ)^q) ≠ 0 := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [hn,small_trace]
    exact pow_ne_zero _ h
  have he := (sample q x y θ).project.least hq (by decide) (orth x y) hs
  rw [mul_one] at he
  exact he

end BoundaryGram
end
