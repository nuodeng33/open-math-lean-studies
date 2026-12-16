import ParityChartB1ReplayData
import ParityValQuestion
import ParityHistFinite

/-! Apply the two scalar finite-word criteria to the complete finite set
of actual masks and tied sites. The real longitudinal parameter remains
arbitrary after the common small-step neighbourhood has been chosen. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem actual_word_data {b : OrthonormalBasis (Fin 3) ℝ E3} {n : ℕ}
    (w : Fin n → OpenMasks b) {i : Site} (hi : H i=0) :
    Val.WordData 1361 intG intE (eSite i) (gSite i) (wordP w) (wordQ w) := by
  refine ⟨?_,gFull_prime_norm,eActual_prime_norm,(actual_cut_coeff_prime hi).2,
    (actual_cut_coeff_prime hi).1,word_residues w⟩
  change ((2:ℤ):PR) ≠ 0
  rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  decide +kernel

private def CutCase {b : OrthonormalBasis (Fin 3) ℝ E3} {n : ℕ}
    (w : Fin n → OpenMasks b) (i : Site) (η : ℝ) :=
  0<n → H i=0 → 0<η → ∀ (z:ℝ) (x y:Val.Vec ℝ),
    Val.OnCut (actualCut i) x → Val.OnCut (actualCut i) y → x.1=1 → y.1=1 →
    Val.OnCut (actualCut i) (Val.walk z (actualT η) intG intE (wordP w) (wordQ w) x (2*n)) →
    Val.OnCut (actualCut i) (Val.walk z (actualT η) intG intE (wordP w) (wordQ w) y (2*n)) →
    x=y

private def LoopCase {b : OrthonormalBasis (Fin 3) ℝ E3} {n m : ℕ}
    (w : Fin n → OpenMasks b) (u : Fin m → OpenMasks b) (i : Site) (η : ℝ) :=
  ∀ (hn : 0<n) (hm : 0<m), H i=0 → w ⟨0,hn⟩ ≠ u ⟨0,hm⟩ →
    0<η → ∀ (z:ℝ) (x:Val.Vec ℝ),
      Val.hit (intG:ℝ) intE (wordP w 0-wordP u 0:ℤ) (wordQ w 0-wordQ u 0:ℤ) x=0 →
      Val.OnCut (actualCut i) x → x.1=1 →
      Val.Returns z (actualT η) intG intE (wordP w) (wordQ w) x (2*n) →
      Val.Returns z (actualT η) intG intE (wordP u) (wordQ u) x (2*m) → False

theorem actual_cut_eventually (h : Val.CutCriterion actualT)
    (b : OrthonormalBasis (Fin 3) ℝ E3) (k : ℕ) :
    ∀ᶠ η in 𝓝 (0:ℝ), ∀ (n:Fin k) (w:Fin n.val→OpenMasks b) (i:Site), CutCase w i η := by
  apply Filter.eventually_all.mpr
  intro n
  apply Filter.eventually_all.mpr
  intro w
  apply Filter.eventually_all.mpr
  intro i
  by_cases hn : 0<n.val
  · by_cases hi : H i=0
    · exact (h 1361 intG intE (eSite i) (gSite i) (wordP w) (wordQ w) (2*n.val)
        (actual_word_data w hi) (by omega)).mono (fun _ h _ _ => h)
    · exact Filter.Eventually.of_forall (fun _ _ h => False.elim (hi h))
  · exact Filter.Eventually.of_forall (fun _ h => False.elim (hn h))

theorem actual_loop_eventually (h : Val.LoopCriterion actualT)
    (b : OrthonormalBasis (Fin 3) ℝ E3) (N : ℕ) :
    ∀ᶠ η in 𝓝 (0:ℝ), ∀ (n m:Fin (N+1)) (w:Fin n.val→OpenMasks b)
      (u:Fin m.val→OpenMasks b) (i:Site), LoopCase w u i η := by
  apply Filter.eventually_all.mpr
  intro n
  apply Filter.eventually_all.mpr
  intro m
  apply Filter.eventually_all.mpr
  intro w
  apply Filter.eventually_all.mpr
  intro u
  apply Filter.eventually_all.mpr
  intro i
  by_cases hn : 0<n.val
  · by_cases hm : 0<m.val
    · by_cases hi : H i=0
      · by_cases hd : w ⟨0,hn⟩≠u ⟨0,hm⟩
        · have hp : wordP w 1=wordP u 1 := by
            rw [wordP,wordP,show pairedLetter w 1=Length827Bridge.full from pairedLetter_odd w 0,
              show pairedLetter u 1=Length827Bridge.full from pairedLetter_odd u 0]
          have hq : wordQ w 1=wordQ u 1 := by
            rw [wordQ,wordQ,show pairedLetter w 1=Length827Bridge.full from pairedLetter_odd w 0,
              show pairedLetter u 1=Length827Bridge.full from pairedLetter_odd u 0]
          have hD : Length827Grid.D≠0 := by norm_num [Length827Grid.D]
          exact (h 1361 Length827Grid.D intG intE (eSite i) (gSite i)
              (wordP w) (wordQ w) (wordP u) (wordQ u) (2*n.val) (2*m.val)
              (actual_word_data w hi) (actual_word_data u hi) (by omega) (by omega) hD
              (word_integral_gaps w) (word_integral_gaps u) hp hq
              (actual_firstQ_quot_nonzero w u hn hm hd)).mono
            (fun _ he _ _ _ _ => he)
        · exact Filter.Eventually.of_forall (fun _ _ _ _ hd' => False.elim (hd hd'))
      · exact Filter.Eventually.of_forall (fun _ _ _ hi' => False.elim (hi hi'))
    · exact Filter.Eventually.of_forall (fun _ _ hm' => False.elim (hm hm'))
  · exact Filter.Eventually.of_forall (fun _ hn' => False.elim (hn hn'))

private theorem arc_row {b : OrthonormalBasis (Fin 3) ℝ E3} {s : ℝ}
    {D : Dynamics (OpenMasks b)} {k : ℕ} {w : Fin k → OpenMasks b}
    {z : ListOf k} (h : Arc D (relaxed b) s w z) (i : Fin (k+1)) :
    z i=(0,s,(z i).2.2) :=
  Prod.ext (h.2 i).1 (Prod.ext (h.2 i).2 rfl)

theorem finite_obstructions_of_actual_criteria
    (hCut : Val.CutCriterion actualT) (hLoop : Val.LoopCriterion actualT) :
    FiniteObstructions := by
  intro b hb X m ρ hm hm' hX hρ hρ' k N hk hn
  filter_upwards [actual_cut_eventually hCut b k,actual_loop_eventually hLoop b N] with η hc hl hη B s hs
  have hs' : s∈B.D.span := by
    rw [B.hSpan]
    exact ⟨(sub_le_self _ hm.le).trans hs.1,hs.2.trans (le_add_of_nonneg_right hm.le)⟩
  constructor
  · intro j hj hjk w i z u hz hu h₀ h₁ h₂ h₃
    have he := hc ⟨j,hjk⟩ w i hj h₀.1 hη
    have hxy := actual_cut_two_starts B.guardData B.good hs' h₀.1
      (fun p q hp hq h₁ h₂ h₃ h₄ => he _ _ _ h₁ h₂ hp hq h₃ h₄)
      (arc_row hz 0) hz.1 (arc_row hu 0) hu.1 h₀.2 h₂.2 h₁.2 h₃.2
    exact (arc_row hz 0).trans ((congrArg (fun x : Plane => ((0,s,x):History.Row)) hxy).trans
      (arc_row hu 0).symm)
  · intro y a a' ha ha'
    by_contra hne
    obtain ⟨j,hj,w,z,hjN,hz,hz₀,hz₁,hfirst⟩ := ha
    obtain ⟨l,hlp,u,v,hlN,hv,hv₀,hv₁,hfirst'⟩ := ha'
    let x := y.2.2
    have h0 : z 0=(0,s,x) := by rw [arc_row hz 0,hz₀]
    have h0' : v 0=(0,s,x) := by rw [arc_row hv 0,hv₀]
    have hEnd : (z (Fin.last j)).2.2=x := by rw [hz₁]
    have hEnd' : (v (Fin.last l)).2.2=x := by rw [hv₁]
    have hf : w ⟨0,hj⟩ ≠ u ⟨0,hlp⟩ := by rwa [hfirst,hfirst']
    have hwY : relaxed b a y := by
      rw [←hz₀,←hfirst]
      exact (hz.1.2 ⟨0,hj⟩).1
    have huY : relaxed b a' y := by
      rw [←hv₀,←hfirst']
      exact (hv.1.2 ⟨0,hlp⟩).1
    obtain ⟨i,hi,hcut⟩ := relaxed_cut y a a' hwY huY hne
    obtain ⟨hR,hR',_,_,hEq,_⟩ := original_two_loops_inputs B.guardData B.good hs'
      hj hlp hf h0 hz.1 h0' hv.1 hEnd hEnd'
    exact hl ⟨j,Nat.lt_succ_of_le hjN⟩ ⟨l,Nat.lt_succ_of_le hlN⟩ w u i hj hlp hi hf hη _ _
      hEq ((actual_cut_iff B.guardData.axis_basis hi 1 x).mpr hcut) rfl hR hR'

#print axioms actual_word_data
#print axioms finite_obstructions_of_actual_criteria


end MAIS.CoinLine.ParityChart
