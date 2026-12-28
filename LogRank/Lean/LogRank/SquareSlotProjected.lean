module

public import LogRank.SquareSlotAccuracy

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d k N : ℕ} {f q v : Key Z d → ℝ}
    {P : Op Z d} {ε : ℝ}

/-- The sensors use only the projections of the prescribed regularizations. -/
def ProjectedWindow (P : Op Z d) (v q : Key Z d → ℝ) (k N : ℕ) (ε : ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ k → ∀ j ≤ N,
    en (read (P * stage v j) q (s+s)) ≤ ε^2*(1 + Angle.mass (P * stage v j))

theorem window_of_projected (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hkd : 2*k ≤ d) (he : 0 < ε) (hN : amp N * ε ≤ 16)
    (hp : Moment.Contractive P) (hr : Cost (hankel v - P*hankel v) (ε^2))
    (hq : en (q-concat f f) ≤ ε^2) (hw : ProjectedWindow P v q k N ε) :
    Window f v k N ε := by
  intro s hs hsk j hj
  have hb := (mul_le_mul_of_nonneg_right (amp_mono hj) he.le).trans hN
  exact (stage_probe v j).certified (amp_ge j) he hb hv hf hd (by omega) hp hr hq
    (hw s hs hsk j hj)

/-- Finite inversion is stable under simultaneous perturbations of the
quadratic test and the input moment space. Idempotence is not required. -/
theorem inversion_projected (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : 2*k ≤ d)
    (he : 0 < ε) (hN : 1 ≤ amp N * ε) (hN' : amp N * ε ≤ 16)
    (hp : Moment.Contractive P) (hr : Cost (hankel v - P*hankel v) (ε^2))
    (hq : en (q-concat f f) ≤ ε^2) (hw : ProjectedWindow P v q k N ε) :
    |f ⬝ᵥ v|^4 ≤ windowConstant d k * ε :=
  inversion_window hd hf hv hc hz hk hkd he hN
    (window_of_projected hd hf hv hkd he hN' hp hr hq hw)

theorem inversion_measured (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : 2*k ≤ d)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hp : Moment.Contractive P) (hi : P*P = P)
    (hr : Angle.mass (hankel v - P*hankel v) ≤ ε^2)
    (hq : en (q-concat f f) ≤ ε^2)
    (hw : ∀ s, 1 ≤ s → s ≤ k → ∀ H : Op Z d, Moment.Contractive H → P*H = H →
      en (read H q (s+s)) ≤ ε^2*(1+Angle.mass H)) :
    |f ⬝ᵥ v|^4 ≤ 2^(10*d^3+30*d^2+10*d+27) * ε := by
  obtain ⟨N,hN,hB⟩ := window_length he he'
  have hm : ProjectedWindow P v q k N ε := by
    intro s hs hsk j _
    exact hw s hs hsk _ (projected_short hp (stage_probe v j).short)
      (by rw [← Matrix.mul_assoc,hi])
  exact (inversion_projected hd hf hv hc hz hk hkd he hN hB hp
    ((mass_cost _).weaken hr) hq hm).trans
      (mul_le_mul_of_nonneg_right (windowConstant_bound d k (by omega)) he.le)

theorem perturb_linear (hf : en f ≤ 1) {a : ℝ} (ha : |a| ≤ ε) :
    en (concat f f + a • f - concat f f) ≤ ε^2 := by
  rw [add_sub_cancel_left,en_factor]
  exact (mul_le_of_le_one_right (sq_nonneg _) hf).trans
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2)

end LogRank.Square
