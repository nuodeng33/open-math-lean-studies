import TurnFinal

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

open PowerSeries Block

variable {r m g n b N j : ℕ}

open StructureCompetition SupportChoice

/-- Simultaneous scaled requests read one shared choice of the selected
central roots. Each complex amplitude is multiplied into the trace
before its divisibility is tested. -/
def Batch (m e b : ℕ) (x : Profile r) (a : Fin N → ℂ) : Prop :=
  ∃ y : Fin r → Series,
    (∀ i, constantCoeff (y i) = U ∧ eqn m (freq i) (x.val i) (y i) = 0) ∧
    ∀ i : Fin N, ∀ z : Profile r, ∀ c, ClearsTrace m z (b+i.val+(m+1)) c →
      ∀ k ≤ b+i.val+(m+1), U^k ∣ U^(c+e) * coeff k (lift (a i) * (∑ l, y l))

theorem scale_cancel {t : ℂ} (ht : t ≠ 0) (c k : ℕ) (y : Series) :
    U^k ∣ U^c * coeff k (lift t * y) ↔ U^k ∣ U^c * coeff k y := by
  unfold lift
  rw [coeff_C_mul,mul_left_comm]
  constructor
  · intro h
    have h' := dvd_mul_of_dvd_right h (const t⁻¹)
    rw [← mul_assoc,show const t⁻¹*const t = 1 by
      unfold const
      rw [← map_mul,inv_mul_cancel₀ ht,map_one],one_mul] at h'
    exact h'
  exact fun h => dvd_mul_of_dvd_right h _

theorem batch_iff {e : ℕ} (hm : 1 ≤ m) (x : Profile r) (a : Fin N → ℂ) :
    Batch m e b x a ↔ a ∈ axes (within m e b N) x := by
  constructor
  · rintro ⟨y,hy,h⟩ i hi
    by_contra hn
    apply hi
    intro z c hz
    exact ⟨y,hy,fun k hk => (scale_cancel hn _ _ _).mp (h i z c hz k hk)⟩
  intro h
  refine ⟨fun i => root m (freq i) (x.val i),
    fun i => ⟨centered _ _ _,root_eq _ _ _ hm⟩,?_⟩
  intro i z c hz k hk
  by_cases ha : a i = 0
  · simp [ha,lift,const]
  have hi : within m e b N x i := by_contra fun hw => ha (h i hw)
  exact (scale_cancel ha _ _ _).mpr ((clearsTrace_iff hm _ _ _).mp (hi z c hz) k hk)

theorem amplitude (hr : 0 < r) (m : ℕ) (x : Profile r) (z : ℂ) :
    (constantCoeff (lift z * traceSeries m x)).coeff 1 / r = z := by
  have hn : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [div_eq_iff hn]
  simp only [traceSeries,lift,const,map_mul,constantCoeff_C,map_sum,centered,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,U]
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_mul_X]
  simp

end SpectralMenu
end
