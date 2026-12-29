import QReuse

noncomputable section
open Matrix MeasureTheory Filter Topology SignEnergy Finset
open scoped Classical
namespace MixedPeriods

variable {Ω : Type} [MeasurableSpace Ω]
variable {μ : Measure Ω} {d : Device Ω} {D a : ℕ}
  {f : Paint → ℝ} {g : Slot → Slot → ℝ} {z : Order21 → ℝ}

theorem row20 (h : Geometry μ d D f g z a) (A : Mask) (hh : A ∈ twoRows)
    (j : Cell) :
    sqMass (fun σ => coefs f σ A) =
    sqMass (fun σ : Order21 => g (σ none) (σ (some j))) := by
  obtain ⟨_,hp,hc⟩ := mem_filter.mp hh
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  simp_rw [fun σ => h.pair σ p q hpq hp]
  exact pair20 hpq g j

theorem improved (h : Geometry μ d D f g z a) (A : Mask) (hh : A ∈ twoRows) :
    excess (batch (reuse h)) A ≤ (Fintype.card Order21:ℝ) *
      (((D:ℝ)^2-(a:ℝ)^2)/20-1) := by
  have h1 : (∑ j : Cell, sqMass (fun σ : Order21 => g (σ none) (σ (some j)))) ≤
      (Fintype.card Order21:ℝ) * ((D:ℝ)^2-(a:ℝ)^2) := by
    unfold sqMass
    rw [sum_comm]
    have hs := sum_le_sum (s := univ) (fun σ _ => le_sub_iff_add_le'.mpr (axisNorm h σ))
    simpa only [sum_const,nsmul_eq_mul,card_univ] using hs
  simp_rw [← row20 h A hh] at h1
  rw [sum_const,nsmul_eq_mul,card_univ,show Fintype.card Cell = 20 by simp [Cell,Hue]] at h1
  change sqMass (fun σ => coefs f σ A) - (Fintype.card Order21:ℝ)*base A ∅ ≤ _
  rw [base,ite_eq_left (mem_filter.mp hh).2.1,mul_one]
  push_cast at h1
  linarith

theorem combine {X : Type} [Fintype X] [Nonempty X] (S : Samples X D)
    (p : ∀ A ∈ twoRows, excess S A ≤ (Fintype.card X:ℝ) *
       (((D:ℝ)^2-(a:ℝ)^2)/20-1)) :
    196629 + a^2 ≤ 2*D^2 := by
  let N := (Fintype.card X:ℝ)
  have hn : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := X))
  have hzero : excess S ∅ = N * ((D:ℝ)^2-1) := by
    unfold excess sqMass base
    simp only [S.origin,empty_par,ite_true,sum_const,nsmul_eq_mul,card_univ]
    unfold N
    ring
  obtain ⟨A,hA⟩ := some_pair
  have hp := (excess_ge S A).trans (p A hA)
  have hc := count_charge hp (excess_ge S) (fun B h => excess_nil S B h) p
  rw [hzero] at hc
  have hm := mass_bound S
  have hh := shift_bound S
  have hu : N * (196629+(a:ℝ)^2) ≤ N * (2*(D:ℝ)^2) := by
    unfold N at *
    linarith only [hc,hm,hh]
  have h₁ := le_of_mul_le_mul_left hu hn
  exact_mod_cast h₁

theorem jointSquare (h : Geometry μ d D f g z a) :
    196629 + a^2 ≤ 2*D^2 :=
  combine (batch (reuse h)) (improved h)

theorem odd315 (h : Geometry μ d D f g z a) (ho : D % 2 = 1) :
    315 ≤ D := by
  by_contra hh
  have h1 : D ≤ 313 := by omega
  have h2 := Nat.pow_le_pow_left h1 2
  have h3 := jointSquare h
  omega

theorem center (h : Geometry μ d D f g z a) (ho : D % 2 = 1)
    {v : ℕ} (hv : v = 1024 * D) :
    322560 ≤ v ∧ 196629 + a^2 ≤ 2*D^2 := by
  have h1 := odd315 h ho
  exact ⟨by omega,jointSquare h⟩

end MixedPeriods
