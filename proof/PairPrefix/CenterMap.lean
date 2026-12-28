module

public import PairPrefix.Center
public import PairRows.Continuity

/-! PAIR-CHARTS. The normalized ordinary rows depend continuously on the raw rows near a nonzero leading coefficient. -/
@[expose] public section
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
noncomputable section

abbrev Coeff (n : ℕ) := Fin (n+1) → ℝ
abbrev Transform (n : ℕ) := Coeff n × ℝ × ℝ

def applyTransform (n : ℕ) (z : Transform n) :=
  taylor z.2.2 (z.2.1 • fromVec n z.1)

def normalizeVec (n : ℕ) (v : Coeff n) :=
  vec n (normal n (fromVec n v))

variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ}
  {m n k : ℕ} {b c d e : ℝ}

lemma transform_continuous (n : ℕ) : ContRows (applyTransform n) := by
  have hf : ContRows (fun z : Transform n => z.2.1 • fromVec n z.1) :=
    ((cont_read n).comp continuous_fst).smul continuous_snd.fst
  exact hf.translate (n := n) (fun z => (natDegree_smul_le ..).trans (fromVec_cap n z.1))
    continuous_snd.snd

lemma normal_fixed (hd : Head n F) : normal n F = F := by
  simp [normal,drift,unit,hd.center,hd.top]

lemma normalize_get (hd : F.natDegree ≤ n) :
    normalizeVec n (vec n F) = vec n (normal n F) := by
  rw [normalizeVec,fromVec_vec hd]

lemma vector_fixed (hd : Head n F) : normalizeVec n (vec n F) = vec n F := by
  rw [normalize_get hd.degree.le,normal_fixed hd]

set_option maxHeartbeats 600000 in
lemma normalize_continuous {v : Coeff n} (hv : (fromVec n v).coeff n ≠ 0) :
    ContinuousAt (normalizeVec n) v := by
  let params : Coeff n → Transform n := fun w =>
    (w,((fromVec n w).coeff n)⁻¹,drift n (fromVec n w))
  have hu := ((cont_read n n).continuousAt (x := v)).inv₀ hv
  have hp : ContinuousAt params v :=
    continuousAt_id.prodMk (hu.prodMk
      ((hu.mul ((cont_read n (n-1)).continuousAt)).div_const n).neg)
  have ht : ContinuousAt (fun z => vec n (applyTransform n z)) (params v) :=
    ((transform_continuous n).vec n).continuousAt
  change ContinuousAt ((fun z => vec n (applyTransform n z)) ∘ params) v
  exact ht.comp hp

lemma normalize_at (hd : Head n F) : ContinuousAt (normalizeVec n) (vec n F) :=
  normalize_continuous (by rw [fromVec_vec hd.degree.le,hd.top];exact one_ne_zero)

end
end MultiplicationBudget.PairPrefix
