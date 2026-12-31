import PeriodWinding

/-! The circle test with a moving additive period table.
Algebraic geometry supplies the labels and the two separation hypotheses. -/

namespace PeriodPath

variable {ι H A B : Type*} [AddCommGroup H]

def project (x : ι → ℝ) : ι → UnitAddCircle := fun i => (x i : UnitAddCircle)

theorem project_add (x y : ι → ℝ) : project (x+y) = project x + project y := by
  funext i
  exact AddCircle.coe_add 1 (x i) (y i)

theorem project_sub (x y : ι → ℝ) : project (x-y) = project x - project y := by
  funext i
  exact AddCircle.coe_sub 1 (x i) (y i)

theorem rational_period (x : ι → ℝ) (u v : ι → ℚ)
    (h : project x = project (fun i => (u i:ℝ)) - project (fun i => (v i:ℝ))) :
    ∀ i, ∃ r : ℚ, x i = r := by
  intro i
  have e : ((x i - ((u i : ℝ) - (v i : ℝ)) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_sub]
    exact sub_eq_zero.mpr (congrFun h i)
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp e
  rw [zsmul_eq_mul,mul_one] at hz
  refine ⟨(z:ℚ)+u i-v i,?_⟩
  push_cast
  linarith

def chart (b : unitInterval → H →+ (ι → ℝ)) (α : A → H) (θ : B → ι → ℚ)
    (j : A × B) (t : unitInterval) : ι → UnitAddCircle :=
  project (b t (α j.1)) + project (fun i => (θ j.2 i : ℝ))

theorem chart_injective
    (b : unitInterval → H →+ (ι → ℝ)) (α : A → H) (θ : B → ι → ℚ)
    (ha : Function.Injective α)
    (hθ : Function.Injective fun u => project fun i => (θ u i : ℝ))
    (t : unitInterval)
    (sep : ∀ x, (∀ i, ∃ r : ℚ, b t x i = r) → x = 0) :
    Function.Injective fun j => chart b α θ j t := by
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  change project (b t (α x)) + project (fun i => (θ u i : ℝ)) =
      project (b t (α y)) + project (fun i => (θ v i : ℝ)) at h
  have e : project (b t (α x - α y)) =
      project (fun i => (θ v i : ℝ)) - project (fun i => (θ u i : ℝ)) := by
    rw [map_sub,project_sub,sub_eq_sub_iff_add_eq_add]
    exact h.trans (add_comm _ _)
  have hx := ha (sub_eq_zero.mp (sep _ (rational_period _ (θ v) (θ u) e)))
  subst y
  exact Prod.ext rfl (hθ (add_left_cancel h))

theorem displacement
    (b : unitInterval → H →+ (ι → ℝ)) (x y : H) (c : ι → ℝ)
    (hinj : Function.Injective fun p => b 1 p - b 0 p)
    (hxy : x ≠ y) : b 1 x - b 1 y + c ≠ b 0 x - b 0 y + c := by
  intro h
  have e := add_right_cancel h
  apply hxy
  apply hinj
  change b 1 x - b 0 x = b 1 y - b 0 y
  rw [sub_eq_sub_iff_add_eq_add] at e ⊢
  exact e.trans (add_comm _ _)

variable [Fintype ι] [Countable A] [Countable B]

/-- Even with every rational translation in the dictionary,
no continuous closed choice can reduce the uniform error below 1/2. -/
theorem additive_gap
    (b : unitInterval → H →+ (ι → ℝ)) (α : A → H) (θ : B → ι → ℚ)
    (ha : Function.Injective α)
    (hθ : Function.Injective fun u => project fun i => (θ u i : ℝ))
    (hb : ∀ x i, Continuous fun t => b t x i)
    (sep : ∀ t x, (∀ i, ∃ r : ℚ, b t x i = r) → x = 0)
    (hinj : Function.Injective fun p => b 1 p - b 0 p)
    (x : H) (c : ι → ℝ) (out : ∀ u, x ≠ α u)
    (loop : project (b 1 x) = project (b 0 x))
    (s : unitInterval → ι → UnitAddCircle) (hs : Continuous s)
    (close : s 1 = s 0) (fits : ∀ t, ∃ j, s t = chart b α θ j t) :
    ∃ t, dist (project (b t x) + project c) (s t) = 1/2 := by
  let lift (j : A × B) (t : unitInterval) :=
     b t x - b t (α j.1) + (c - fun i => (θ j.2 i : ℝ))
  have hchart (j : A × B) : Continuous (chart b α θ j) := by
    apply continuous_pi
    intro i
    exact ((AddCircle.continuous_mk' (1:ℝ)).comp (hb (α j.1) i)).add continuous_const
  apply continuous_gap (chart b α θ) hchart
      (fun t => chart_injective b α θ ha hθ t (sep t)) s hs fits close
      (fun t => project (b t x) + project c) (congrArg (· + project c) loop) lift
  · intro j t i
    have h : project (lift j t) = project (b t x) + project c - chart b α θ j t := by
      unfold lift chart
      rw [project_add,project_sub,project_sub]
      abel
    exact congrFun h i
  · intro j i
    exact ((hb x i).sub (hb (α j.1) i)).add continuous_const
  · intro j
    exact displacement b x (α j.1) _ hinj (out j.1)

end PeriodPath
