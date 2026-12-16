import ParityB5Original
import ParityValCriterion
import ParityChartB1Parameter

/-! Appendix B.6, over the exact projective matrices on every admissible
compact box. This supplies the original arbitrary-curvature bounded-block
assertion, separately from the physical low-energy slab version. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart.B6
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Mixed MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original
open MAIS.CoinLine.ParityChart MAIS.CoinLine.Parity.History MAIS.CoinLine.ParityChart.B5
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem finite_claims (b : OrthonormalBasis (Fin 3) ℝ E3) (hb : b 0=unitAxis) (k N : ℕ) :
    ∀ᶠ η in 𝓝 (0:ℝ), 0<η → ∀ (ζ : ℝ) (K : Set Plane) (hK : IsCompact K),
       CutClaim (boxMap η ζ b K hK) (guards η ζ b) 0 (posCut b) k ∧
       LoopClaim (boxMap η ζ b K hK) (guards η ζ b) 0 N := by
  have hC := actual_cut_eventually (Val.cut_criterion actualT_tendsto actualT_ne) b k
  have hL := actual_loop_eventually (Val.loop_criterion actualT_tendsto actualT_ne) b N
  filter_upwards [hC,hL] with η hc hl hη ζ K hK
  constructor
  · intro n hn hnk w i z z' h h' h₀ h₁ h₀' h₁'
    have hv := hc ⟨n,hnk⟩ w i hn h₀.1 hη ζ
      (actualCoord b 1 (z 0).2.2) (actualCoord b 1 (z' 0).2.2)
      ((actual_cut_iff hb h₀.1 1 _).mpr h₀.2) ((actual_cut_iff hb h₀.1 1 _).mpr h₀'.2)
      rfl rfl ((trail_cut hη hb h.1 h₀.1).mpr h₁.2) ((trail_cut hη hb h'.1 h₀.1).mpr h₁'.2)
    exact Prod.ext ((h.2 0).1.trans (h'.2 0).1.symm)
      (Prod.ext ((h.2 0).2.trans (h'.2 0).2.symm) (actualCoord_inj hb 1 hv))
  · intro u a a' h h'
    by_contra hne
    obtain ⟨n,hn,w,z,hN,hz,hs,he,ha⟩ := h
    obtain ⟨m,hm,v,t,hmN,ht,hs',he',ha'⟩ := h'
    have hwv : w ⟨0,hn⟩≠v ⟨0,hm⟩ := fun he => hne (ha.symm.trans (he.trans ha'))
    have h₀ := (hz.1.2 ⟨0,hn⟩).1.2.1
    have h₁ := (ht.1.2 ⟨0,hm⟩).1.2.1
    change relaxed b (w ⟨0,hn⟩) (z 0) at h₀
    change relaxed b (v ⟨0,hm⟩) (t 0) at h₁
    rw [hs] at h₀
    rw [hs'] at h₁
    obtain ⟨i,htie,hcut⟩ := relaxed_cut u _ _ h₀ h₁ hwv
    have hU : u=(0,0,u.2.2) := by
      rw [←hs]
      exact Prod.ext (hz.2 0).1 (Prod.ext (hz.2 0).2 rfl)
    rw [hU] at h₀ h₁
    have hEq := first_weak_term_eq hη hb 0 u.2.2 h₀ h₁
    rw [←pairedLetter_first w hn,←pairedLetter_first v hm] at hEq
    have hR := trail_returns hη hb hz.1 (he.trans hs.symm)
    have hR' := trail_returns hη hb ht.1 (he'.trans hs'.symm)
    rw [hs] at hR
    rw [hs'] at hR'
    exact hl ⟨n,Nat.lt_succ_of_le hN⟩ ⟨m,Nat.lt_succ_of_le hmN⟩ w v i hn hm htie hwv hη ζ
      (actualCoord b 1 u.2.2) hEq ((actual_cut_iff hb htie 1 _).mpr hcut) rfl hR hR'

/-- The finite-code parameters can meet any prespecified total length.
The argument only enlarges the outer length, never the cutoff k on
short-return collisions. -/
private theorem choose_block {E : ℝ} (hE : 1 < E) (A : ℕ) (B : ℕ → ℕ) (F L : ℕ) :
    ∃ r : ℝ, ∃ k N : ℕ, 1 ≤ r ∧ 0 < k ∧ 0 < N ∧ L ≤ k*N ∧
       r^(B k+F*N)*(r+A)^(k*N) ≤ E^(k*N)*r^(k*N) := by
  let r : ℝ := 1 + (A:ℝ)/(E-1)
  have hD : 0 < E-1 := sub_pos.mpr hE
  have hE0 : 0<E := by linarith
  have hr : 1≤r := le_add_of_nonneg_right (by positivity)
  have hr0 : 0<r := zero_lt_one.trans_le hr
  let t := E*r/(r+A)
  have ht : 1<t := by
    unfold t
    rw [one_lt_div (by positivity)]
    have h₁ : r*(E-1)=E-1+A := by unfold r; field_simp
    linarith
  obtain ⟨k,hk⟩ : ∃ k : ℕ, r^F<t^k := pow_unbounded_of_one_lt _ ht
  have hk' : 0<k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hk
    exact not_lt.mpr (one_le_pow₀ hr) hk
  have ht' : 1<t^k/r^F := (one_lt_div (by positivity)).mpr hk
  obtain ⟨N₀,hN₀⟩ := pow_unbounded_of_one_lt (r^(B k)) ht'
  let N := N₀+L+1
  have hsize : L ≤ k*N :=
    (show L≤N by unfold N;omega).trans (Nat.le_mul_of_pos_left N hk')
  have h2 : r^(B k) ≤ (t^k/r^F)^N :=
    hN₀.le.trans (pow_le_pow_right₀ ht'.le (by unfold N;omega))
  refine ⟨r,k,N,hr,hk',by unfold N;omega,hsize,?_⟩
  rw [div_pow,le_div_iff₀ (by positivity),←pow_mul,←pow_mul,←pow_add] at h2
  unfold t at h2
  rwa [div_pow,le_div_iff₀ (by positivity),mul_pow E] at h2

/-- A single block length and small-step neighborhood serve all real
curvatures ζ=-q and all positive-start compact boxes. Every counted
word uses the original open masks with weak boundary choices, both
normalized readout signs, and the fixed full negative letter. -/
theorem original_finite_block (b : OrthonormalBasis (Fin 3) ℝ E3) (hb : b 0=unitAxis)
    {ξ : ℝ} (hξ : 0<ξ) (L : ℕ) :
    ∃ j : ℕ, 0<j ∧ L≤j ∧
      ∀ᶠ η : ℝ in 𝓝 0, 0<η → ∀ (ζ : ℝ) (K : Set Plane) (hK : IsCompact K),
        maxWords (boxMap η ζ b K hK) (guards η ζ b) j ≤ exp (ξ*j) := by
  letI : Nonempty (OpenMasks b) := ⟨(arbitrary_gate_open_mask hb 0).choose⟩
  letI : Nonempty Site := ⟨(⟨0,by decide⟩,⟨0,by decide⟩)⟩
  let E := exp ξ
  have hE : 1<E := one_lt_exp_iff.mpr hξ
  obtain ⟨r,k,N,hrk,hk,hN,hsize,hbound⟩ := choose_block hE (Fintype.card (OpenMasks b))
    (fun l => Fintype.card (cutKeys (OpenMasks b) Site l)) (Fintype.card Site) L
  have hn := Nat.mul_pos hk hN
  refine ⟨k*N,hn,hsize,?_⟩
  filter_upwards [finite_claims b hb k (k*N)] with η hη hpos ζ K hK
  obtain ⟨hc,hl⟩ := hη hpos ζ K hK
  have hdiff : ∀ u a a', guards η ζ b a u → guards η ζ b a' u → a≠a' → ∃ l, posCut b l u :=
    fun u a a' ha ha' hn => relaxed_cut u a a' ha.2.1 ha'.2.1 hn
  have heq : E^(k*N) = exp (ξ*((k*N:ℕ):ℝ)) := by simpa only [E,mul_comm ξ] using (Real.exp_nat_mul ξ (k*N)).symm
  rw [←heq]
  unfold maxWords
  apply csSup_le (range_nonempty _)
  rintro _ ⟨u,rfl⟩
  have hKeys := obstruction_keys hl hc hdiff (axes (η:=η) (ζ:=ζ) (hK:=hK) hn u)
  exact le_of_mul_le_mul_right ((keyed_count hk hKeys hrk).trans hbound)
    (pow_pos (zero_lt_one.trans_le hrk) _)

#print axioms finite_claims
#print axioms original_finite_block
end MAIS.CoinLine.ParityChart.B6
end

