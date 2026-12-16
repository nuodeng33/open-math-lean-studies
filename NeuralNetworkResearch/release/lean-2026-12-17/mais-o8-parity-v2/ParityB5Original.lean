import ParityB5Asymptotic
import ParityB5Projective

/-! The published B.5 limsup at a fixed transcendental step and arbitrary
fixed curvature. No limit of the step and no qRay aperture occur. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart.B5
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Mixed MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original
open MAIS.CoinLine.ParityChart MAIS.CoinLine.Parity.History
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {b : OrthonormalBasis (Fin 3) ℝ E3} {η ζ : ℝ} {K : Set Plane} {hK : IsCompact K}

theorem actualT_transcendental (ht : Transcendental ℚ η) : Transcendental ℤ (actualT η) := by
  apply Transcendental.restrictScalars (S:=ℚ) Int.cast_injective
  intro h
  let r : ℚ := (255499169:ℚ)/1017554298/(2*827^2*308947)
  have hr : (r:ℝ)≠0 := by norm_num [r]
  have he : actualT η = ((r:ℝ)*η)^2 := by
    unfold actualT
    congr 1
    norm_num [r,sideScale,eps,L,hiddenD,Length827Grid.D]
    ring
  rw [he] at h
  exact ht (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hr) (isAlgebraic_rat ℚ r)
    (IsAlgebraic.of_pow (by decide : 0<2) h))

local notation "D₅" => boxMap η ζ b K hK
local notation "P₅" => guards η ζ b

theorem trail_returns (hη : 0<η) (hb : b 0=unitAxis) {n : ℕ}
    {w : Fin n → OpenMasks b} {z : ListOf n}
    (ht : Trail D₅ P₅ (slab D₅) w z) (he : z (Fin.last n)=z 0) :
    Val.Returns ζ (actualT η) intG intE (wordP w) (wordQ w) (actualCoord b 1 (z 0).2.2) (2*n) := by
  obtain ⟨r,_,h⟩ := trail_walk hη hb ht (Fin.last n)
  exact ⟨r,by simpa only [walk,Fin.val_last,he] using h⟩

theorem trail_cut (hη : 0<η) (hb : b 0=unitAxis) {n : ℕ}
    {w : Fin n → OpenMasks b} {z : ListOf n}
    (ht : Trail D₅ P₅ (slab D₅) w z) {i : Site} (hi : H i=0) :
    Val.OnCut (actualCut i) (walk η ζ b w (z 0).2.2 (2*n)) ↔
      g (planeH b (z (Fin.last n)).2.2) i=0 := by
  obtain ⟨r,hr,he⟩ := trail_walk hη hb ht (Fin.last n)
  rw [Fin.val_last] at he
  rw [he,←actual_cut_iff hb hi 1,Val.OnCut,Val.OnCut]
  simp only [Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
  rw [mul_left_comm (actualCut i) r, mul_right_inj' hr.ne']

theorem all_cut (hη : 0<η) (htr : Transcendental ℤ (actualT η)) (hb : b 0=unitAxis) (k : ℕ) :
    CutClaim D₅ P₅ 0 (posCut b) k := by
  intro n hn _ w i z z' h h' h₀ h₁ h₀' h₁'
  have hv := (actual_word_data w h₀.1).cut (z:=ζ) htr (by omega : 0<2*n)
    ((actual_cut_iff hb h₀.1 1 _).mpr h₀.2) ((actual_cut_iff hb h₀.1 1 _).mpr h₀'.2)
    rfl rfl ((trail_cut hη hb h.1 h₀.1).mpr h₁.2) ((trail_cut hη hb h'.1 h₀.1).mpr h₁'.2)
  exact Prod.ext ((h.2 0).1.trans (h'.2 0).1.symm)
    (Prod.ext ((h.2 0).2.trans (h'.2 0).2.symm) (actualCoord_inj hb 1 hv))

theorem all_loop (hη : 0<η) (htr : Transcendental ℤ (actualT η)) (hb : b 0=unitAxis) (N : ℕ) :
    LoopClaim D₅ P₅ 0 N := by
  intro u a a' h h'
  by_contra hne
  obtain ⟨n,hn,w,z,_,hz,hs,he,ha⟩ := h
  obtain ⟨m,hm,v,t,_,ht,hs',he',ha'⟩ := h'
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
  refine (actual_word_data w htie).no_distinct (actual_word_data v htie)
    htr (by omega) (by omega) hiddenD_ne (word_integral_gaps w) (word_integral_gaps v)
    ?_ ?_ (actual_firstQ_quot_nonzero w v hn hm hwv) hEq
    ((actual_cut_iff hb htie 1 _).mpr hcut) rfl hR hR'
  · change intP (pairedLetter w (2*0+1))=intP (pairedLetter v (2*0+1))
    rw [pairedLetter_odd,pairedLetter_odd]
  · change intQ (pairedLetter w (2*0+1))=intQ (pairedLetter v (2*0+1))
    rw [pairedLetter_odd,pairedLetter_odd]

theorem axes {n : ℕ} (hn : 0<n) (u : History.Row) (w : Fin n → OpenMasks b)
    (hw : w ∈ pointWords D₅ P₅ n u) : Arc D₅ P₅ 0 w (History.run D₅ w u.1 u.2) := by
  obtain ⟨z,hz,he⟩ := (Finset.mem_filter.mp hw).2
  have hrun : z = History.run D₅ w u.1 u.2 := by
    funext i
    induction i using Fin.induction with
    | zero => exact he
    | succ i ih => rw [(hz.2 i).2,History.run_succ,ih]
  rw [←hrun]
  refine ⟨hz,fun i => ⟨?_,?_⟩⟩
  · induction i using Fin.induction with
    | zero => exact (hz.2 ⟨0,hn⟩).1.1
    | succ i ih => rw [(hz.2 i).2];rfl
  · have hs := (hz.1 i).2.1
    exact hs

/-- B.5 over an arbitrary compact positive-start box, with `ζ=-q` any
fixed real number. We allow the negative full-mask letter without
its guard, as in the obstruction argument. If a letter's projective
denominator vanishes it is inadmissible; no continuation through
zero is counted. The proof works even without invertibility, so the
nonsingular box hypothesis of the paper is not needed for this bound. -/
theorem limit_upper (hη : 0 < η) (ht : Transcendental ℚ η) (hb : b 0 = unitAxis) :
    limsup (fun n : ℕ =>
      (maxWords D₅ P₅ n)^(1/(n:ℝ))) atTop ≤ 1 := by
  letI : Nonempty (OpenMasks b) := ⟨(arbitrary_gate_open_mask hb 0).choose⟩
  letI : Nonempty Site := ⟨(⟨0,by decide⟩,⟨0,by decide⟩)⟩
  have htr := actualT_transcendental ht
  exact limsup_words (all_loop hη htr hb) (all_cut hη htr hb)
    (fun u a a' ha ha' hn => relaxed_cut u a a' ha.2.1 ha'.2.1 hn) (fun n => axes (n:=n))

#print axioms limit_upper
end MAIS.CoinLine.ParityChart.B5
