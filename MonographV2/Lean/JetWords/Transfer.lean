import JetWords.Residual
namespace JetWords
noncomputable section
variable {m : Layout}

theorem scalar_transfer (a b d s z t : ℝ) (hb : 0 < b) (hd : 0 < d) (hs : 0 < s)
    (hh : |b*(s*z) - a*d*s*t| < a*d*s) :
    |a/b * t - z/d| < a/b := by
  have hp : 0 < b*d*s := by positivity
  apply (mul_lt_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
  rw [show b*d*s*(a/b*t - z/d) = -(b*(s*z) - a*d*s*t) by field_simp;ring,
    abs_neg,show b*d*s*(a/b)=a*d*s by field_simp]
  exact hh

def Test.radiusReal (d : Test) (i : ℕ) : ℝ :=
  ((d.r i).1:ℝ) / (d.r i).2

def Test.inverseReal (d : Test) (i j : ℕ) : ℝ :=
  ((d.weight i j):ℝ)/d.denominator

theorem one_row {v : X m → ℝ} {u : Fin m.k → ℝ} {y : ℕ → ℝ} {state : State}
    (hm : m.valid = true) (hv : UnitBox v) (hu : UnitBox u)
    (rep : Represents state v u y) (d : Test) (ends : Array ℕ)
    (hden : 0 < d.denominator) (hn : ∀ j < d.arity, ends.getD j 0 < state.count)
    {i : ℕ} (h : d.line m state ends i = true) :
    ∃ hi : d.offset+i < m.n, 0 < d.radiusReal i ∧
      |d.radiusReal i * v ⟨d.offset+i,hi⟩ -
        ∑ j : Fin d.arity, d.inverseReal i j * y (ends.getD j.val 0)| < d.radiusReal i := by
  rw [Test.line,checkRow,decide_eq_true_eq] at h
  obtain ⟨hp,hb,hi,hrm,hbd⟩ := h
  have hr := valid_accumulate rep d ends i hn
  have step := (row_estimate hm hv hu hr ⟨d.offset+i,hi⟩ hp hb hrm).trans_lt
    (Int.cast_lt.mpr hbd)
  refine ⟨hi,?_,?_⟩
  · unfold Test.radiusReal
    have hds : (0:ℤ) < d.denominator*scale := mul_pos hden (by decide)
    rw [mul_assoc] at hp
    exact div_pos (by exact_mod_cast pos_of_mul_pos_left hp hds.le) (by exact_mod_cast hb)
  · unfold Test.radiusReal Test.inverseReal
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div,← div_mul_eq_mul_div]
    simp only [Int.cast_mul] at step
    exact scalar_transfer _ _ _ _ _ _ (by exact_mod_cast hb) (by exact_mod_cast hden)
      scale_pos step

theorem guard_pos {v : X m → ℝ} {u : Fin m.k → ℝ} {y : ℕ → ℝ} {s : State}
    (hv : UnitBox v) (hu : UnitBox u) (rep : Represents s v u y)
    {i : ℕ} (hi : i < s.count) (hb : guardPositive (s.atIndex i) = true) :
    0 < y i := by
  obtain ⟨x,hx,_,_,he⟩ := rep i hi
  rw [hx,guardPositive,decide_eq_true_eq] at hb
  change mass x.a + mass x.q < x.c at hb
  have hh : (mass x.a:ℝ) + (mass x.q:ℝ) < (x.c:ℝ) := by exact_mod_cast hb
  have a := (abs_le.mp (dot_bound hv x.a)).1
  have q := (abs_le.mp (dot_bound (features_unit hv hu) x.q)).1
  apply pos_of_mul_pos_right _ scale_pos.le
  rw [← he, Jet.value]
  linarith only [a,q,hh]

open ChapterSixVolume

def Residuals (d : Test) (v : X m → ℝ) (ends : Array ℕ) (y : ℕ → ℝ) : Prop :=
  (∀ i : Fin d.arity, ∃ h : d.offset+i.val < m.n, 0 < d.radiusReal i.val ∧
    |d.radiusReal i.val * v ⟨d.offset + i.val,h⟩ -
      ∑ j : Fin d.arity, d.inverseReal i.val j.val * y (ends.getD j.val 0)| <
        d.radiusReal i.val) ∧
  (d.guard = true → 0 < y (ends.getD d.arity 0))

theorem residuals_of_accepts {ops : Array GraphOp} {data : Array Input}
    {ends : Array ℕ} {d : Test} (ha : accepts m data ops ends d = true)
    {v : X m → ℝ} (hv : UnitBox v) {x y : ℕ → ℝ}
    (hr : GraphRealizes ops x y)
    (hi : ∀ j, GraphOp.input j ∈ ops.toList → Within (data.getD j default) v (x j)) :
    Residuals d v ends y := by
  dsimp only [accepts, Test.success] at ha
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ha
  obtain ⟨⟨⟨hm,hlen⟩,hok⟩,⟨hden,hn⟩,hl,hg⟩ := ha
  obtain ⟨u,hu,rep⟩ := graph_sound m data hm hlen hok hv hr hi
  constructor
  · exact fun i => one_row hm hv hu rep d ends hden hn (hl i i.isLt)
  · intro h
    simp only [h,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hg
    exact guard_pos hv hu rep hg.1 hg.2

#print axioms one_row
#print axioms residuals_of_accepts
end
end JetWords
