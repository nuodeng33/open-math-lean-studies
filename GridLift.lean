module
public import GridPhysicalScore
@[expose] public section

/-! Lift an ordered list of integers to an actual measurable set of
Gaussian rows. This proof is independent of the list and its generator. -/
open MeasureTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry.Grid

variable {v : ℝ≥0} {l m h i k d n a b : ℕ}

def site (i : ℕ) (q : Row) := i < 49152 ∧ q.2 ∈ piece i ∧
  positive i = decide (0 < q.1 / norm₂ q.2)

def Packet (v : ℝ≥0) (l h n : ℕ) : Prop :=
  ∃ S : Set Row, MeasurableSet S ∧ (n:ℝ)/2^48 ≤ (rowLaw v).real S ∧
    ∀ q ∈ S, (q ∈ supplement ∧ q ∉ baseline 4) ∧ ∃ i, l ≤ i ∧ i < h ∧ site i q

theorem empty_packet (v : ℝ≥0) (l h : ℕ) : Packet v l h 0 :=
  ⟨∅,MeasurableSet.empty,by simp,by simp⟩

theorem packet_join (hl : l ≤ m) (hh : m ≤ h)
    (ha : Packet v l m a) (hb : Packet v m h b) : Packet v l h (a+b) := by
  obtain ⟨A,hA,hA',hs⟩ := ha
  obtain ⟨B,hB,hB',ht⟩ := hb
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro q hx hy
    obtain ⟨i,_,hi,h₁,h₂,h₃⟩ := (hs q hx).2
    obtain ⟨j,hj,_,g₁,g₂,g₃⟩ := (ht q hy).2
    have he := piece_unique h₁ g₁ (h₃.trans g₃.symm) h₂ g₂
    omega
  refine ⟨A ∪ B,hA.union hB,?_,?_⟩
  · rw [measureReal_union hd hB,Nat.cast_add,add_div]
    exact add_le_add hA' hB'
  · rintro q (hq|hq)
    · obtain ⟨hx,i,h1,h2,hy⟩ := hs q hq
      exact ⟨hx,i,h1,h2.trans_le hh,hy⟩
    · obtain ⟨hx,i,h1,h2,hy⟩ := ht q hq
      exact ⟨hx,i,hl.trans h1,h2,hy⟩

theorem cell_lower (hv : v ≠ 0) (hk : k ≤ 128) (hd : upper i ≤ d^2) :
    (amount i k d:ℝ) / 2^48 ≤
      (rowLaw v).real (ratios (piece i) (band (positive i) k)) := by
  have hb := band_bound (positive i) hk
  have ha := piece_lower hv hd
  rw [ratio_law hv (piece_m i) (piece_cone i) (band_m _ _)]
  have hu : 0 < (upper i:ℝ) := by unfold upper; positivity
  have hd' : 0 < (d:ℝ) := by
    have hl : (upper i:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hd
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hs : 0 < (scale : ℝ) := by unfold scale; positivity
  refine le_trans ?_ (mul_le_mul ha hb (by positivity) measureReal_nonneg)
  have hm : (amount i k d:ℝ) * (scale * 22 * upper i * d) ≤ 448*(read k:ℝ)*2^48 := by
    exact_mod_cast Nat.div_mul_le_self (448*read k*2^48) (scale*22*upper i*d)
  rw [read_eq k hk] at hm
  field_simp
  linarith only [hm]

theorem packet_score (hv : v ≠ 0) (he : key a < h) : Packet v (key a) h (score a) := by
  unfold score
  split
  next hg =>
    have hn := hg
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hn
    obtain ⟨⟨⟨⟨hi,hk⟩,hd⟩,_⟩,_⟩ := hn
    refine ⟨_,ratios_m (piece_m _) (band_m _ _),cell_lower hv hk hd,?_⟩
    intro q hq
    refine ⟨included hg hq,key a,le_rfl,he,hi,hq.1,?_⟩
    have ht := (signed_band hk hq.2).1
    cases hp : positive (key a) <;> simp [hp,Triangle.y] at ht ⊢ <;> linarith
  next => exact empty_packet _ _ _

theorem packet_budget (hv : v ≠ 0) (ht : Budget l h n) : Packet v l h n := by
  induction ht with
  | zero => exact empty_packet _ _ _
  | append ha hb _ ih =>
    rw [Nat.add_comm]
    exact packet_join ha hb.le ih (packet_score hv hb)
  | join hl hh _ _ ih jh => exact packet_join hl hh ih jh

#print axioms packet_budget
end MAIS.CoinLine.Mixed.Geometry.Grid
