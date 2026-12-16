import ParityPrefix

/-! Strict transfer and the certified sup-norm slack over the *real*
    plane. All admissible memberships at a tied cut are retained. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Plane
open Length827Trap

def advance (d : ℤ × ℤ) (w : W) : W :=
  (((s:ℝ)*w.1+(d.1:ℝ)/1000000)/(t:ℝ),
   ((s:ℝ)*w.2+(d.2:ℝ)/1000000)/(t:ℝ))

theorem tpos : (0:ℝ) < t := by norm_num [t]

theorem pull_real (d : ℤ × ℤ) (a : Vec) (w : W) :
    lin (pull d a) w = (t:ℝ) * lin a (advance d w) := by
  have ht := tpos
  unfold pull lin advance
  dsimp only
  push_cast
  field_simp
  <;> ring

def strictMargin (r : ℕ) (a : Vec) (w : W) :=
  (r:ℝ)*((a.x.natAbs:ℝ)+(a.y.natAbs:ℝ)) < 10000 * lin a w

def positive (w : W) := 0 < w.1 ∧ 0 < w.2

theorem positive_active {w : W} (h : positive w) {i : ℕ} (hi : 1 ≤ i) : 0 < lin (cut i) w := by
  simp only [lin,cut]
  push_cast
  have he : (1:ℝ) ≤ i := by exact_mod_cast hi
  obtain ⟨h1,h2⟩ := h
  have h0 : 0 < 3060*12*(i:ℝ)-5 := by linarith
  have hh : 0 < 3060*(255+5*(i:ℝ))+12 := by positivity
  nlinarith only [mul_pos h0 h2, mul_pos hh h1]

theorem real_trap {b : Bool} {w : W} {m : Length827Bridge.Mask}
    (h : w ∈ polygon b) (hm : compatible m w) :
    let v := advance (Length827Bridge.forward m) w
    let z := advance back v
    positive v ∧ (∀ i, 1 ≤ i → i ≤ 68 → 0 < lin (cut i) v) ∧
    z ∈ core (!b) ∧ ∀ a ∈ region (!b), strictMargin (slack b) a z := by
  obtain ⟨j,r,hj,he⟩ := prefix_cell h hm
  obtain ⟨_,ok⟩ := row_ok r
  have passed := certified hj ok
  let v := advance (offset j) w
  let z := advance back v
  have result (a : Vec) (ha : a ∈ X :: Y :: (region (!b)).map
      (fun f => pull back (shrink (slack b) f))) : 0 < lin a v := by
    apply pos_of_mul_pos_right _ tpos.le
    unfold v
    rw [←pull_real]
    exact passed _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hp : positive v := by
    have hx := result X (by simp)
    have hy := result Y (by simp)
    norm_num [X,Y,lin] at hx hy
    exact ⟨by linarith,by linarith⟩
  have margin (a : Vec) (ha : a ∈ region (!b)) : strictMargin (slack b) a z := by
    have h0 := result _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ha,rfl⟩)))
    rw [pull_real] at h0
    have h1 : 0 < lin (shrink (slack b) a) z := pos_of_mul_pos_right h0 tpos.le
    unfold strictMargin
    simp only [lin,shrink] at h1 ⊢
    push_cast at h1 ⊢
    simp only [Nat.cast_natAbs, Int.cast_abs]
    linarith
  rw [he]
  refine ⟨hp,fun i hi _ => positive_active hp hi,?_,margin⟩
  intro a ha
  have h' := margin a ha
  unfold strictMargin at h'
  have hz : (0:ℝ) ≤ (slack b:ℝ)*((a.x.natAbs:ℝ)+(a.y.natAbs:ℝ)) := by positivity
  change 0 < lin a z
  linarith

end MAIS.CoinLine.Parity.Plane
