import FermatWordValues

namespace FermatWord
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def active (V : I → J → ℤ) : Finset J := Finset.univ.filter (fun j => ∃ i, V i j ≠ 0)

theorem active_iff (V : I → J → ℤ) (j : J) :
    j ∈ active V ↔ ∃ i, V i j ≠ 0 := by simp [active]

theorem active_row (V : I → J → ℤ) (h : I → ℤ) (j : J)
    (hj : row V h j ≠ 0) : j ∈ active V := by
  rw [active_iff]
  by_contra! hv
  exact hj (by simp [row,hv])

def cut (V : I → J → ℤ) (r : J → ℤ) (j : J) (i : I) (k : J) : ℤ :=
  r j * V i k - V i j * r k

def shift (V : I → J → ℤ) (c : I → ℚ) (r : J → ℤ) (j : J) (w : ℚ) (i : I) : ℚ :=
  c i + (V i j : ℚ) * w / r j

theorem drops (V : I → J → ℤ) (h : I → ℤ) (j : J)
    (hj : row V h j ≠ 0) : (active (cut V (row V h) j)).card < (active V).card := by
  apply Finset.card_lt_card
  have sub : active (cut V (row V h) j) ⊆ active V := by
    intro k hk
    by_contra hn
    have hz : ∀ i, V i k = 0 := by
      rw [active_iff] at hn
      push Not at hn
      exact hn
    obtain ⟨i,hi⟩ := (active_iff _ _).mp hk
    exact hi (by simp [cut,row,hz])
  apply (Finset.ssubset_iff_of_subset sub).mpr
  refine ⟨j,active_row V h j hj,?_⟩
  rw [active_iff]
  rintro ⟨i,hi⟩
  exact hi (by simp [cut,mul_comm])

omit [Fintype I] in
theorem row_rewrite (V : I → J → ℤ) (c : I → ℚ)
    (r : J → ℤ) (j : J) (hj : r j ≠ 0) (w : ℚ) (y : J → ℝ)
    (hw : dot r y = (w:ℝ)) :
    chart V c y = chart (cut V r j) (shift V c r j w)
                         ((r j : ℝ)⁻¹ • y) := by
  have hp : (r j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
  funext i
  have ed : dot (cut V r j i) y =
      (r j : ℝ) * dot (V i) y - V i j * dot r y := by
    simp [cut,dot,sub_mul, Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  simp only [chart,origin,ray,Pi.add_apply,shift,dot_scale,ed,hw,
    Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast]
  field_simp
  ring

def along (h : I → ℤ) (c : I → ℚ) : ℚ := ∑ i, (h i : ℚ)*c i

theorem cut_chart (V : I → J → ℤ) (c : I → ℚ) (h : I → ℤ)
    (j : J) (hj : row V h j ≠ 0) (r : ℚ) (y : J → ℝ)
    (hr : dot h (chart V c y) = (r:ℝ)) :
    chart V c y = chart (cut V (row V h) j) (shift V c (row V h) j (r - along h c))
        ((row V h j : ℝ)⁻¹ • y) := by
  apply row_rewrite _ _ _ _ hj
  rw [chart_row] at hr
  have eh : (along h c : ℝ) = dot h (origin c) := by
    simp [along,dot,origin]
  rw [Rat.cast_sub,eh]
  exact eq_sub_of_add_eq' hr


omit [Fintype I] in
theorem chart_line (V : I → J → ℤ) (c : I → ℚ) (j : J)
    (y : J → ℝ) (t : ℝ) :
    ∃ z, chart V c z = fun i => chart V c y i + V i j * t := by
  classical
  let u : J → ℝ := fun k => if j = k then t else 0
  refine ⟨y+u, ?_⟩
  funext i
  have h : dot (V i) u = V i j * t := by simp [dot,u]
  simp only [chart,ray,Pi.add_apply,dot_add,h,add_assoc]

def residue (V : I → J → ℤ) (c : I → ℚ) (b : ℝ) : Set (I → ℝ) :=
  {x | (∃ y, x = chart V c y) ∧
    ∃ (d : ℕ) (_ : NeZero d) (a : I → ZMod d), (∀ i, a i ≠ 0) ∧
      Balanced a b ∧ ¬ Removable a ∧ x = point a}

theorem violate (V : I → J → ℤ) (c : I → ℚ) (b : ℝ)
    (hV : (active V).Nonempty) (hs : (residue V c b).Nonempty) :
    ∃ y, ¬ConstantAge b (chart V c y) := by
  obtain ⟨x,⟨y,hy⟩,d,_,a,ha,_,hn,hx⟩ := hs
  obtain ⟨j,hj⟩ := hV
  by_contra! hc
  apply hn
  apply line_removes a ha (fun i => V i j) ((active_iff _ _).mp hj) b
  intro t
  obtain ⟨z,hz⟩ := chart_line V c j y t
  rw [← hy,hx] at hz
  simpa only [hz,point] using hc z

end
end FermatWord
