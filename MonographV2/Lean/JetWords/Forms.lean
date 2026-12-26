import JetWords.Transfer

namespace JetWords
noncomputable section
open ChapterSixVolume
variable {m : Layout}

abbrev Pair := ℤ × ℤ

def ratio (a : Pair) : ℝ := (a.1 : ℝ) / a.2
def Component (z : ℤ) (a : Pair) : Prop := 0 < a.2 ∧ a.1 * scale / a.2 = z
instance (z : ℤ) (a : Pair) : Decidable (Component z a) := by
  unfold Component
  infer_instance

theorem approx {z : ℤ} {a : Pair} (h : Component z a) :
    |(scale:ℝ) * ratio a - (z:ℝ)| ≤ 1 := by
  have hh := floor_err (a.1*scale) a.2 h.1
  rw [h.2, Int.cast_mul, mul_comm,mul_div_assoc] at hh
  exact hh

def Match (m : Layout) (r : Input) (center : Pair) (row : ℕ → Pair) : Prop :=
  Component r.center center ∧ ∀ j : X m, Component (r.atIndex j.val) (row j.val)

instance (m : Layout) (r : Input) (center : Pair) (row : ℕ → Pair) :
    Decidable (Match m r center row) := by unfold Match; infer_instance

def expected (v : X m → ℝ) (center : Pair) (row : ℕ → Pair) : ℝ :=
  ratio center + ∑ j : X m, ratio (row j.val)*v j

theorem match_within {r : Input} {c : Pair} {a : ℕ → Pair} (h : Match m r c a)
    {v : X m → ℝ} (hv : UnitBox v) :
    Within r v (expected v c a) := by
  have ha : |(scale:ℝ) * (∑ j : X m, ratio (a j.val)*v j) - dot (r.linear m) v| ≤
      (m.n:ℝ) := by
    rw [dot,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : X m, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_assoc,← sub_mul,abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hv j)).trans (approx (h.2 j))
      _ = _ := by simp
  unfold Within expected
  rw [mul_add, add_sub_add_comm, add_comm (m.n:ℝ)]
  exact (abs_add_le _ _).trans (add_le_add (approx h.1) ha)

def below (n : ℕ) : GraphOp → Bool
  | .input i => decide (i < n)
  | _ => true

def fits (n : ℕ) (g : Array GraphOp) := g.toList.all (below n)

theorem from_forms {ops : Array GraphOp} {data : Array Input}
    {ends : Array ℕ} {d : Test} (ha : accepts m data ops ends d = true)
    {n : ℕ} (hn : fits n ops = true)
    (c : ℕ → Pair) (A : ℕ → ℕ → Pair)
    (hc : ∀ j : Fin n, Match m (data.getD j.val default) (c j.val) (A j.val))
    {v : X m → ℝ} (hv : UnitBox v) {x y : ℕ → ℝ} (hr : GraphRealizes ops x y)
    (hx : ∀ j : Fin n, x j.val = expected v (c j.val) (A j.val)) :
    Residuals d v ends y := by
  rw [fits,List.all_eq_true] at hn
  apply residuals_of_accepts ha hv hr
  intro j hj
  have hj' := hn _ hj
  rw [below,decide_eq_true_eq] at hj'
  have hit := match_within (hc ⟨j, hj'⟩) hv
  rw [← hx] at hit
  exact hit

#print axioms from_forms
end
end JetWords
