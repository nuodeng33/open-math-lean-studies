import TraceClear

open Polynomial AffineLift
noncomputable section
namespace TraceCost

open Matrix (trace)
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

variable {K : Type*} [Field K]

theorem field_action (ψ : K →+* T) {x : K} (hx : x ≠ 0) {w : T} (hw : w ≠ 0) :
    w * ψ x ≠ 0 := by
  intro h
  have ha := congrArg (fun a : T => a * ψ x⁻¹) h
  rw [mul_assoc,← map_mul,mul_inv_cancel₀ hx,map_one,mul_one,zero_mul] at ha
  exact hw ha

theorem numerator_value {q : ℕ} (hq : 0 < q) {z : R} (r : R)
    (π : R →+* T) (ψ : K →+* T) (hz : π z = 0)
    {B : Matrix ι ι R} {N : Matrix ι ι K} (hn : N*N = 0)
    {M : Matrix ι ι K} {H : Matrix ι ι T} {t : T} (ht : t^(q+1) = 0)
    (hb : π.mapMatrix B = ψ.mapMatrix N + t • (ψ.mapMatrix M + t • H)) :
    π (num q z r B) = (scalar q).leadingCoeff •
      (t^q * ψ (trace ((N*M)^q) + trace ((N*M)^q))) := by
  have hn' : ψ.mapMatrix N * ψ.mapMatrix N = 0 := by rw [← map_mul,hn,map_zero]
  rw [num_boundary π _ hq hz,hb,top_trace hq ht hn',map_add,map_trace,map_pow,map_mul]

theorem numerator_ne [CharZero K] [Module.IsTorsionFree ℤ T] {q : ℕ} (hq : 0 < q)
    {z : R} (r : R) (π : R →+* T) (ψ : K →+* T) (hz : π z = 0)
    {B : Matrix ι ι R} {N : Matrix ι ι K} (hn : N*N = 0)
    {M : Matrix ι ι K} {H : Matrix ι ι T} {t : T} (ht : t^(q+1) = 0)
    (hy : t^q ≠ 0) (hb : π.mapMatrix B = ψ.mapMatrix N + t • (ψ.mapMatrix M + t • H))
    (hs : trace ((N*M)^q) ≠ 0) :
    π (num q z r B) ≠ 0 := by
  rw [numerator_value hq r π ψ hz hn ht hb,← two_mul]
  exact smul_ne_zero (scalar_lead hq) (field_action ψ (mul_ne_zero two_ne_zero hs) hy)

def Clears (φ : R →+* S) (u : R) (y : S) (b : ℕ) : Prop :=
  ∃ c : R, φ c = (φ u)^b * y

theorem clears_double {φ : R →+* S} {u : R} {y : S} {b : ℕ} (h : Clears φ u y b) :
    Clears φ u (y+y) b := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c+c,by rw [map_add,hc,mul_add]⟩

theorem clears_half {φ : R →+* S} {u : R} {y : S} {b : ℕ} (h2 : ∃ c : R, c+c=1)
    (h : Clears φ u (y+y) b) : Clears φ u y b := by
  obtain ⟨c,hc⟩ := h2
  obtain ⟨a,ha⟩ := h
  refine ⟨a*c,?_⟩
  rw [map_mul,ha,mul_assoc,add_mul,← mul_add,← map_add,hc,map_one,mul_one]

end TraceCost
end
