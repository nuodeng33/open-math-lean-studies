import MovingLineTolerance
import BoxExtremum
import IntervalChain
/-! QUARTIC-COMPETITION §3: a strict miss for the actual eleven-history
tolerance test admits a margin uniform on *all* feasible moving line data
before dividing by the A coefficient, even for horizontal limiting lines. -/
namespace MF25.ChapterSix.HistoryJets
open Set MF25.ChapterSix.Quartic Metric
noncomputable section
theorem actual_miss_iff_uniform_margin (h:Upper) (b η:ℝ) (hη:0≤η) :
    η < eL56 (baseAt h b) ↔ ∃ a δ : ℝ, 0<δ ∧ ∀ k s, present k s →
    upperSq h k ≤ η^2 →
    Real.sqrt (η^2-upperSq h k)+δ < |errLine s (a,b)| := by
  constructor
  · intro he
    obtain ⟨a,ha⟩ := (lt_ciSup_iff (eL56_bounded (baseAt h b))).mp he
    let d := infDist (atPlane h (a,b)) (closure rawTilted)
    change η<d at ha
    let δ := (d-η)/2
    have dh : 0<δ := by dsimp [δ];linarith
    refine ⟨a,δ,dh,?_⟩
    intro k s hp hk
    let r := Real.sqrt (η^2-upperSq h k)
    have hr : r^2=η^2-upperSq h k := Real.sq_sqrt (sub_nonneg.mpr hk)
    have hpos : 0≤upperSq h k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hr' : r≤η := (sq_le_sq₀ (Real.sqrt_nonneg _) hη).mp (by linarith only [hr,hpos])
    by_contra! hbad
    have hs := (sq_le_sq₀ (abs_nonneg _) (add_nonneg (Real.sqrt_nonneg _) dh.le)).mpr hbad
    rw [sq_abs] at hs
    have test : upperSq h k + (errLine s (a,b))^2 ≤ (η+δ)^2 := by
      nlinarith only [hr,hs,mul_le_mul_of_nonneg_right hr' dh.le]
    have hd : d≤η+δ := (actual_tilt_tolerance h (a,b) (η+δ) (by linarith)).mpr ⟨k,s,hp,test⟩
    dsimp [δ] at hd;linarith
  · rintro ⟨a,δ,dh,H⟩
    apply lt_of_lt_of_le _ (le_ciSup (eL56_bounded (baseAt h b)) a)
    change η < infDist (atPlane h (a,b)) (closure rawTilted)
    by_contra! hx
    obtain ⟨k,s,hp,hk,hint⟩ := (actual_interval_tolerance h a b η hη).mp hx
    exact (not_lt_of_ge ((interval_iff ..).mp hint)) (lt_trans (by linarith : Real.sqrt (η^2-upperSq h k)<_+δ) (H k s hp hk))
/-- In an open miss the same sign certificate holds throughout an open B-interval,
without a lower bound on |p|: the margin is applied before division. -/
theorem actual_miss_stable_partition (h:Upper) (b η:ℝ) (hη:0≤η) (hm : η < eL56 (baseAt h b)) :
    ∃ a δ : ℝ, 0<δ ∧ ∀ k s, present k s → upperSq h k ≤ η^2 →
      let r := Real.sqrt (η^2-upperSq h k)
      (∀ b', |b'-b|<δ → r < errLine s (a,b')) ∨
      (∀ b', |b'-b|<δ → errLine s (a,b') < -r) := by
  obtain ⟨a,δ,dh,H⟩ := (actual_miss_iff_uniform_margin h b η hη).mp hm
  refine ⟨a,δ,dh,?_⟩; intro k s hp hk
  have HE := H k s hp hk
  have hb : |s.b|≤1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
    rw [sq_abs]; nlinarith only [s.unit,sq_nonneg s.a]
  have hd (b' : ℝ) (hbd: |b'-b|<δ) : |errLine s (a,b')-errLine s (a,b)| < δ := by
    have e : errLine s (a,b')-errLine s (a,b)=s.b*(b'-b) := by unfold errLine;dsimp;ring
    rw [e,abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans_lt hbd
  rcases lt_abs.mp HE with h₁|h₂
  · left; intro b' hy;linarith only [h₁,(abs_lt.mp (hd b' hy)).1]
  · right; intro b' hy;linarith only [h₂,(abs_lt.mp (hd b' hy)).2]
#print axioms actual_miss_iff_uniform_margin
#print axioms actual_miss_stable_partition
end
end MF25.ChapterSix.HistoryJets
