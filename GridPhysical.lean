module
public import GridFace
public import TriangleGram
@[expose] public section

/-! The four disjuncts used by the supplemental L4 test. We use the
actual readout, hidden Euclidean length and the attained W maximum.
The two signed C cones are expressed using their squared inequalities. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

def tilt (s : ℝ) (u : Hidden) := s*(u.2.2-u.2.1)

def lock (q : Row) (s : ℝ) :=
  (s = 1 ∨ s = -1) ∧ 0 < s*q.1 ∧ 0 < tilt s q.2 ∧
  norm₂ q.2 ^ 2 ≤ 81 * tilt s q.2 ^ 2 ∧
  -81 * tilt s q.2 ^ 2 ≤ norm₂ q.2 ^ 2 - q.1^2 ∧
  norm₂ q.2 ^ 2 - q.1^2 ≤ tilt s q.2 ^ 2 / 8

def supplement : Set Row := {q | (∃ s d, Pure 4 q s d) ∨ ∃ s, lock q s}

def classified : Set Row := baseline 4 ∪ supplement

variable {q : Row} {t s d : ℝ}

theorem scale_gate (u : Hidden) (t : ℝ) (x : Point) : gate (t • u) x = t*gate u x := by
  simp only [gate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem pure_down (ht : 0 < t) (h : Pure 4 (t • q) s d) :
    Pure 4 q s (d/t) := by
  have hl (i : Datum 4) : i ∈ live 4 (t • q).2 ↔ i ∈ live 4 q.2 := by
    rw [mem_live,mem_live,g,g,Prod.smul_snd,scale_gate]
    simp [ht]
  have hr (i j : Datum 4) : ratio (t • q).2 i j = t^2 * ratio q.2 i j := by
    simp only [ratio,g,Prod.smul_snd,scale_gate]
    ring
  refine ⟨⟨div_pos h.crit.pos ht,?_,?_⟩,fun i hi => h.same i ((hl i).mpr hi),?_⟩
  · intro i hi j hj
    rw [div_pow,le_div_iff₀ (by positivity),mul_comm,←hr]
    exact h.crit.bound i ((hl i).mpr hi) j ((hl j).mpr hj)
  · obtain ⟨i,hi,j,hj,he⟩ := h.crit.hit
    refine ⟨i,(hl i).mp hi,j,(hl j).mp hj,?_⟩
    rw [div_pow,eq_div_iff (by positivity),mul_comm,←hr,he]
  · have he := h.gap
    rw [Prod.smul_fst,smul_eq_mul] at he
    rw [sub_pos,div_lt_iff₀ ht]
    linarith only [he]

theorem lock_down (ht : 0 < t) (h : lock (t • q) s) : lock q s := by
  have he : tilt s (t • q.2) = t*tilt s q.2 := by
    simp only [tilt,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
    ring
  simp only [lock,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,he,norm2_smul ht.le,mul_pow] at h
  obtain ⟨hs,ha,hb,hn,hl,hu⟩ := h
  refine ⟨hs,?_,?_,?_,?_,?_⟩
  · apply (mul_lt_mul_iff_right₀ ht).mp
    linarith only [ha]
  · simpa [ht] using hb
  · apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
    linarith only [hn]
  · apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
    linarith only [hl]
  · apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
    linarith only [hu]

theorem supplement_down (ht : 0 < t) (h : t • q ∈ supplement) : q ∈ supplement := by
  rcases h with ⟨s,d,hw⟩|⟨s,hc⟩
  · exact Or.inl ⟨s,d/t,pure_down ht hw⟩
  · exact Or.inr ⟨s,lock_down ht hc⟩

#print axioms supplement_down
end MAIS.CoinLine.Mixed.Geometry
