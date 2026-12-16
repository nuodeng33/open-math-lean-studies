import ParitySingleSharp

/-! A shared positive scalar reserve for every actually alternating tail.
No estimate requiring contraction on each individual step is used. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Filter Real
open scoped Topology

/-- Pointwise one-sided two-step bound gives an eventual geometric tail.
The negative middle coefficient must be retained: its contribution
improves the threshold from order sqrt(E) to E/2. -/
theorem reserve_envelope {A q : ℕ → ℝ} {κ E : ℝ}
    (hA : ∀ n, 0 < A n) (hκ : 0 < κ) (hκ' : κ < 1)
    (hq : Tendsto q atTop (𝓝 (2-κ)))
    {B : ℝ} (hB : 0 < B) (hB' : ∀ᶠ n in atTop, A (n+1) ≤ B*A n)
    (hE : E < 2*κ)
    (hbound : ∀ᶠ n in atTop,
      A (n+2)+(2-q (n+1))*A (n+1) ≤ (q n-1+E)*A n) :
    ∃ θ ∈ Set.Ioo (0:ℝ) 1, ∃ C > (0:ℝ),
      ∀ᶠ n in atTop, ∀ j : ℕ, A (n+j) ≤ C*θ^j*A n := by
  let e := min (κ/4) ((2*κ-E)/8)
  have he : 0 < e := lt_min (by linarith) (by linarith)
  have heκ : e ≤ κ/4 := min_le_left _ _
  have heE : e ≤ (2*κ-E)/8 := min_le_right _ _
  let b := 1+κ-2*e
  have hb : 1 ≤ b := by unfold b; linarith
  have hb' : 0 < b := by linarith
  let W n := A (n+1)+b*A n
  have hp n : 0 < W n := add_pos (hA _) (mul_pos hb' (hA _))
  have hW n : A n ≤ W n := by
    unfold W
    linarith only [mul_le_mul_of_nonneg_right hb (hA n).le,hA (n+1)]
  let θ := 1-e
  have hθ : 0 < θ := by unfold θ; linarith
  have Hq : ∀ᶠ n in atTop, |q n-(2-κ)| < e := by
    have hs : Tendsto (fun n => |q n-(2-κ)|) atTop (𝓝 0) := by
      simpa using (hq.sub_const (2-κ)).abs
    exact hs.eventually (gt_mem_nhds he)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Hq.and hbound)
  have hWstep (n : ℕ) (hn : N≤n) : W (n+1) ≤ θ*W n := by
    have hk := (abs_lt.mp (hN n hn).1).2
    have hk' := (abs_lt.mp (hN (n+1) (by omega)).1).2
    have hbnd := (hN n hn).2
    have h1 : q n-1+E ≤ θ*b := by
      unfold θ b
      nlinarith only [hk,heE,he,sq_nonneg e,mul_nonneg (show 0≤1-κ by linarith) he.le]
    have h2 : b-(2-q (n+1)) ≤ θ := by unfold b θ; linarith
    have hx := mul_le_mul_of_nonneg_right h1 (hA n).le
    have hy := mul_le_mul_of_nonneg_right h2 (hA (n+1)).le
    change A (n+2)+b*A (n+1) ≤ θ*(A (n+1)+b*A n)
    nlinarith only [hbnd,hx,hy]
  have hWgeom (n : ℕ) (hn : N≤n) (j : ℕ) : W (n+j) ≤ θ^j*W n := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        W (n+(j+1)) ≤ θ*W (n+j) := by simpa only [Nat.add_assoc] using hWstep (n+j) (by omega)
        _ ≤ θ*(θ^j*W n) := mul_le_mul_of_nonneg_left ih hθ.le
        _ = θ^(j+1)*W n := by rw [pow_succ]; ring
  let C := B+b
  have hC : 0 < C := add_pos hB hb'
  refine ⟨θ,⟨hθ,by unfold θ;linarith⟩,C,hC,?_⟩
  filter_upwards [eventually_ge_atTop N,hB'] with n hn hBn
  intro j
  have hw : W n ≤ C*A n := by unfold W C; nlinarith only [hBn]
  calc
    A (n+j) ≤ W (n+j) := hW _
    _ ≤ θ^j*W n := hWgeom n hn j
    _ ≤ θ^j*(C*A n) := mul_le_mul_of_nonneg_left hw (pow_nonneg hθ.le _)
    _ = C*θ^j*A n := by ring

open private MAIS.CoinLine.Parity.SingleTail.abs_pair from ParitySingleRatios in
/-- Direct actual one-sided alternating recurrence with a global bound. -/
theorem physical_reserve_input {η : ℝ} (he : 0 < η)
    {Y : ℕ → State} (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0) (hAlt : Alternates Y) :
    ∀ᶠ n in atTop,
      amplitude Y (n+2)+(2-curvature η (Y (n+1)))*amplitude Y (n+1)
        ≤ (curvature η (Y n)-1+1000000*η^2)*amplitude Y n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hAlt
  filter_upwards [eventually_ge_atTop N] with n hn
  have H := MAIS.CoinLine.Parity.SingleTail.abs_pair (ha0 n) (ha0 (n+1)) (ha0 (n+2)) (hN n hn)
    (hN (n+1) (by omega)) (two_step_with_eta he hy n)
  unfold amplitude
  linarith only [(abs_le.mp H).2]

theorem physical_reserve_envelope {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {Y : ℕ → State} {U : Hidden}
    (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hAlt : Alternates Y)
    (hql : η/2 < limitQ η U-1) (hqu : limitQ η U < 2)
    (hwide : 500000*η^2 < 2-limitQ η U) :
    ∃ θ ∈ Set.Ioo (0:ℝ) 1, ∃ C > (0:ℝ),
      ∀ᶠ n in atTop, ∀ j : ℕ, amplitude Y (n+j) ≤ C*θ^j*amplitude Y n := by
  obtain ⟨l,B,hl,hB,hs⟩ := physical_ratio_bound he he' hy ha0 ha hu hAlt hql hqu
  have hp n : 0 < amplitude Y n := abs_pos.mpr (ha0 n)
  have hB' : ∀ᶠ n in atTop, amplitude Y (n+1) ≤ B*amplitude Y n := by
    filter_upwards [hs] with n hn
    exact (div_le_iff₀ (hp n)).mp hn.2
  have hQ : Tendsto (fun n => curvature η (Y n)) atTop (𝓝 (2-(2-limitQ η U))) := by
    simpa only [sub_sub_cancel] using curvature_limit η ha hu
  exact reserve_envelope hp (by linarith) (by linarith) hQ hB hB'
    (by linarith only [hwide]) (physical_reserve_input he hy ha0 hAlt)

#print axioms reserve_envelope
#print axioms physical_reserve_envelope

end MAIS.CoinLine.Parity.SingleTail
