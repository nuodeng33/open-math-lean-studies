module
public import StripGeometry
@[expose] public section

/-! Finite positive-logit threshold for a small positive-class gradient.
Neither the threshold nor the contraction depends on time or masks. -/
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}
variable {z μ ω : ℝ} {a : Datum L}

structure Rate (L : ℕ) (ε η ω μ z : ℝ) (a : Datum L) : Prop extends Regime L ε η where
  anch : anchor a
  neg : label a = -1
  weight : ω = minWeight L ε / 2
  wp : 0 < ω
  mp : 0 < μ
  ml : μ ≤ 1
  mh : μ * (2*B L) ≤ η * (ω/2)
  zp : 0 < z
  zm : z ≤ μ
  zc : z * B L ^ 3 ≤ ω/256

theorem get_rate (v : Regime L ε η) : ∃ ω μ z a, Rate L ε η ω μ z a := by
  obtain ⟨a,ha,ha'⟩ := get_anchor v
  let o := minWeight L ε / 2
  have hp := v.pos
  have hb := bpos L
  have ho : 0 < o :=
    half_pos (div_pos v.eps (pow_pos (Lpos a.1) 2))
  let m := min 1 (η * (o/2) / (2*B L))
  have hm : 0 < m := by unfold m;positivity
  refine ⟨o,m,min m (o/256 / (B L)^3),a,v,ha,ha',rfl,ho,hm,min_le_left _ _,
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _),by positivity,min_le_left _ _,?_⟩
  exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

structure Chilled (ε ω z : ℝ) (a : Datum L) (S : Net m) : Prop where
  low : ω ≤ residual ε S a
  high : ∀ i : Datum L, label i = 1 → residual ε S i ≤ weight ε i*z

theorem threshold (v : Rate L ε η ω μ z a) (S : Net m)
    (h : ∀ i : Datum L, good i → 1/z ≤ f S (x i)) :
    Chilled ε ω z a S := by
  have hz := v.zp
  constructor
  · have ha := h a (Or.inr v.anch)
    rw [v.weight, residual,v.neg]
    have hh : Real.exp (-1*f S (x a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [ha,one_div_pos.mpr hz])
    exact div_le_div₀ (weight_pos v.eps v.upper a).le
      (weight_lb v.upper a) (by positivity) (by linarith)
  · intro i hi
    rw [residual,hi,one_mul,div_le_iff₀ (by positivity)]
    have he : 1/z ≤ 1 + Real.exp (f S (x i)) := by
      linarith only [h i (.inl hi), Real.add_one_le_exp (f S (x i))]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hz).mp he)
      (weight_pos v.eps v.upper i).le]

theorem Chilled.bound (v : Rate L ε η ω μ z a) (ch : Chilled ε ω z a S)
    (K : Finset (Datum L)) (φ : Datum L → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ i ∈ K, 0 ≤ φ i ∧ φ i ≤ t) :
    (∑ i ∈ K, residual ε S i * label i * φ i) ≤ t*z ∧
    (a ∈ K → (∑ i ∈ K, residual ε S i * label i * φ i) ≤ t*z - ω*φ a) := by
  have h' (I : Finset (Datum L)) (hi : I ⊆ K) :
      (∑ i ∈ I, residual ε S i * label i * φ i) ≤ t*z := by
    calc
      _ ≤ ∑ i ∈ I, weight ε i*(t*z) := by
        apply Finset.sum_le_sum
        intro i ii
        have ⟨h0,h1⟩ := h i (hi ii)
        have hw := weight_pos v.eps v.upper i
        have hz := v.zp
        rcases dich i with h2|h2
        · rw [h2,mul_one,mul_comm t,←mul_assoc]
          exact mul_le_mul (ch.high i h2) h1 h0 (by positivity)
        · rw [h2]
          have hn := res_pos v.eps v.upper S i
          linarith only [mul_nonneg hn.le h0,mul_nonneg hw.le (mul_nonneg ht hz.le)]
      _ ≤ ∑ i : Datum L, weight ε i*(t*z) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        exact fun i _ _ => mul_nonneg (weight_pos v.eps v.upper i).le (mul_nonneg ht v.zp.le)
      _ = _ := by rw [←Finset.sum_mul,total_weight v.length,one_mul]
  refine ⟨h' K (by rfl),fun ha => ?_⟩
  rw [← Finset.add_sum_erase K _ ha,v.neg]
  linarith only [h' (K.erase a) (Finset.erase_subset _ _),
    mul_le_mul_of_nonneg_right ch.low (h a ha).1]

def rd (ε : ℝ) (S : Net m) (j : Fin m) (L : ℕ) :=
  ∑ i ∈ live L (S j).2, residual ε S i * label i * g (S j).2 i
def pr (ε : ℝ) (S : Net m) (j : Fin m) (L : ℕ) :=
  ∑ i ∈ live L (S j).2, residual ε S i * label i * ip (x i) (probe L)

theorem Chilled.gradient (v : Rate L ε η ω μ z a) (ch : Chilled ε ω z a S)
    (u : Hot L s (S j)) :
    rd ε S j L ≤ 2*B L*A s (S j)*z ∧ pr ε S j L ≤ B L ^ 2*z ∧
    (a ∈ live L (S j).2 →
      rd ε S j L ≤ 2*B L*A s (S j)*z - ω*g (S j).2 a ∧
      pr ε S j L ≤ B L ^ 2*z - ω) := by
  have hb := bpos L
  have hp := u.read
  have hr := ch.bound v (live L (S j).2) (g (S j).2) (2*B L*A s (S j)) (by positivity)
    (fun i hi => ⟨(mem_live.mp hi).le,(le_abs_self _).trans ((gate_bound (point_length i) _).trans
      (show B L * N (S j) ≤ _ by linarith only [mul_le_mul_of_nonneg_left u.thin hb.le]))⟩)
  have hk (i : Datum L) : 1 ≤ ip (x i) (probe L) :=
    show (1:ℝ) ≤ 1 + (p i:ℝ)*height L + c i*0 by
      linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (p i))
        (show 0 ≤ height L by linarith only [(height_range v.toRegime).1])]
  have ht := ch.bound v (live L (S j).2) (fun i => ip (x i) (probe L)) ((B L)^2)
    (sq_nonneg _) (fun i _ => by
      have he : ip (x i) (probe L) = gate (point (x i)) (probe L) := rfl
      refine ⟨zero_le_one.trans (hk i),?_⟩
      try dsimp only
      rw [he,sq]
      exact (le_abs_self _).trans ((gate_bound (probe_size v.toRegime) _).trans
        (mul_le_mul_of_nonneg_left (point_length i) hb.le)))
  refine ⟨hr.1,ht.1,fun ha => ⟨hr.2 ha,?_⟩⟩
  unfold pr
  linarith only [ht.2 ha,mul_le_mul_of_nonneg_left (hk a) v.wp.le]

#print axioms Chilled.gradient
#print axioms threshold

end MAIS.CoinLine.Mixed.Geometry
