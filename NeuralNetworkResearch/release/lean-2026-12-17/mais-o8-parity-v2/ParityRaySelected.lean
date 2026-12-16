import ParityRayNegative
import ParityRayPositive

/-! Actual two-tie endpoint isolation in §5. No external enumeration
and no auxiliary hypothesis about lists of candidate orientations. -/
namespace MAIS.CoinLine.ParityIsolation.Select
open Finset
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

theorem selected {a b n μ m σ v : ℤ} (hm : 0 < m)
    (hμ : 0 < μ) (hμb : μ ≤ b) (ha : 0 ≤ a)
    (hf : σ = -1 → b < a) (hc : families σ b n μ m)
    (hv : v = if σ = 1 then μ-(827-n)*b else (n-1)*b+μ)
    (he : deficit v (σ*b) a = 762055129*m) :
    σ=1 ∧ b=12*m ∧ a=5*m ∧ v= -7195*m := by
  rcases hc with ⟨rfl,hd,⟨rfl,_,hl,hu⟩|⟨rfl,hm',hl,hu⟩⟩|
    ⟨rfl,hb,hμm,⟨rfl,hm'⟩|⟨rfl,hm'⟩⟩|⟨rfl,hb,hμm,⟨rfl,hm'⟩|⟨rfl,hm'⟩⟩
  · norm_num at hv he
    rw [hv] at he
    obtain ⟨hb,ha⟩ := pos227 hm hμ hμb hd hl hu ha he
    exact ⟨rfl,hb,ha,by omega⟩
  · norm_num at hv he hf
    rw [hv] at he
    exact (neg227 hm hm' hμ hμb hd hl hu hf.le he).elim
  · norm_num at hv he
    rw [show v=m*(-1118) by omega,show b=m*3 by omega] at he
    exact (elimC454 hm hm' ha (by omega) he).elim
  · norm_num at hv he hf
    rw [show v=m*1360 by omega,show -b=m*(-3) by omega] at he
    exact (elimB454 hm hm' ha (by omega) he).elim
  · norm_num at hv he
    rw [show v=μ*(-583) by omega,show b=μ*4 by omega,
      show 762055129*m=2286165387*μ by omega] at he
    exact (elimC681 hμ (by omega) ha (by omega) he).elim
  · norm_num at hv he hf
    rw [show v=μ*2721 by omega,show -b=μ*(-4) by omega,
      show 762055129*m=2286165387*μ by omega] at he
    exact (elimB681 hμ (by omega) ha (by omega) he).elim

theorem visible_two_tie_ray {η : ℝ} {S : State} {U : Hidden}
    (hη : 0 < η) (h : VisibleEnd η S U) (hE : energy (unpack S) ≤ 47/η)
    (htie : ∃ i j : Site, i ≠ j ∧ g U i = 0 ∧ g U j = 0) :
    ∃ s > (0:ℝ), U = terminal η s := by
  obtain ⟨P,n,μ,m,hμ,hμb,hm,hz,hc,_,he⟩ := original_families h hE htie
  have hv : P.z-827*P.a = if P.sign = 1 then μ-(827-(n:ℤ))*P.b else ((n:ℤ)-1)*P.b+μ := by
    rw [hz,intercept]
    simp only [L,Nat.cast_ofNat]
    split <;> ring
  obtain ⟨hs,hb,ha,hv⟩ := selected hm hμ hμb (Int.natCast_nonneg P.a)
    (fun hσ => by exact_mod_cast P.falling hσ) hc hv he
  have hz' : P.z = -3060*m := by omega
  have hb' : (P.b:ℝ) = 12*(m:ℝ) := by exact_mod_cast hb
  have ha' : (P.a:ℝ) = 5*(m:ℝ) := by exact_mod_cast ha
  have hsc := P.lambda_pos
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  refine ⟨9924*P.scale*(m:ℝ)*Real.sqrt η,by positivity,?_⟩
  rw [terminal,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hη).ne']
  refine P.rep.trans ?_
  rw [hs,hz',ha',hb']
  ext <;> simp [ray,V] <;> ring

#print axioms selected
#print axioms visible_two_tie_ray
end MAIS.CoinLine.ParityIsolation.Select
