import SliceGroupTrace

namespace SliceGroup
open Sum
variable {I J : Type*} [Fintype I] [Fintype J]
variable {e : (I ⊕ J) → (I ⊕ J) → ℝ}

theorem forced_defect (hn : ∀ x y, 0 ≤ e x y) (sym : ∀ x y, e x y = e y x)
    (kill : ∀ i k : I, e (inl i) (inl k) = 0)
    (z : ℝ) (h : ∀ i : I, rows e (inl i) = z) :
    (Fintype.card I : ℝ) * z ≤ ∑ j : J, rows e (inr j) := by
  have b : 0 ≤ boxR e :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _
  have a := trace_balance e sym
  have hx : boxV e = 0 := by simp [boxV,kill]
  simp only [h,hx,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at a
  linarith only [a,b]

theorem more_on_small (hn : ∀ x y, 0 ≤ e x y) (sym : ∀ x y, e x y = e y x)
    (hh : Fintype.card J < Fintype.card I)
    (kill : ∀ i k : I, e (inl i) (inl k) = 0)
    (z : ℝ) (h : ∀ i : I, rows e (inl i) = z)
    (pos : ∃ x y, 0 < e x y) : ∃ j : J, z < rows e (inr j) := by
  by_contra! ha
  have w := trace_bound e hn sym z z (fun i => (h i).ge) ha
  have hh' : (Fintype.card J : ℝ) < Fintype.card I := by exact_mod_cast hh
  have hz : boxV e = 0 := by simp [boxV,kill]
  have hz' : z ≤ 0 := by
    by_contra! hp
    have := mul_lt_mul_of_pos_right hh' hp
    linarith only [w,hz,this]
  obtain ⟨x,y,hxy⟩ := pos
  have he : e x y ≤ rows e x := Finset.single_le_sum (fun k _ => hn x k) (Finset.mem_univ y)
  have hx : rows e x ≤ z := by
    cases x with
    | inl i => exact (h i).le
    | inr j => exact ha j
  exact (not_lt_of_ge (he.trans (hx.trans hz'))) hxy

def sides (x y : I ⊕ J) : ℝ :=
  match x,y with
  | inl _,inr _ => 1
  | inr _,inl _ => 1
  | _,_ => 0

theorem sharp_half (he : Fintype.card I = Fintype.card J) [Nonempty I] [Nonempty J] :
    let a : (I ⊕ J) → (I ⊕ J) → ℝ := sides
    (∀ i k : I, a (inl i) (inl k) = 0) ∧ (∀ x y, a x y = a y x) ∧
    (∀ x y, 0 ≤ a x y) ∧ (∀ x, rows a x = (Fintype.card I : ℝ)) ∧
    (∃ x y, 0 < a x y) := by
  dsimp only
  refine ⟨fun i k => rfl,?_,?_,?_,?_⟩
  · intro x y
    cases x <;> cases y <;> rfl
  · intro x y
    cases x <;> cases y <;> simp [sides]
  · intro x
    cases x <;> simp [rows, Fintype.sum_sum_type, sides,he]
  · exact ⟨inl (Classical.arbitrary I),inr (Classical.arbitrary J),zero_lt_one⟩

end SliceGroup
