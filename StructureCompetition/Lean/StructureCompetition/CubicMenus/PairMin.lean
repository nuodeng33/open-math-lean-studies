module

public import StructureCompetition.CubicMenus.FirstMin

@[expose] public section

namespace StructureCompetition.CubicMenus

variable {f g : ℕ → ℝ} {a b k i j : ℕ}

/-- The derivative argument is only used on the two decreasing
integer segments. On the binding line the second one is reversed. -/
def bindingCost (f g : ℕ → ℝ) (k i : ℕ) := f i + g (k-i)

structure BestPair (f g : ℕ → ℝ) (k : ℕ) (uv : ℕ × ℕ) : Prop where
  left : 1 ≤ uv.1
  right : 1 ≤ uv.2
  total : uv.1+uv.2 ≤ k
  optimal : ∀ i j, 1 ≤ i → 1 ≤ j → i+j ≤ k → f uv.1 + g uv.2 ≤ f i + g j

lemma bind_diff (hf : FallingConvex f 1 (k-1)) (hg : FallingConvex g 1 (k-1))
    (ha : FirstMinimum f 1 (k-1) a) (hb : FirstMinimum g 1 (k-1) b)
    (hlo : k-b ≤ i) (hij : i ≤ j) (hhi : j < a) :
    bindingCost f g k (i+1) - bindingCost f g k i ≤
    bindingCost f g k (j+1) - bindingCost f g k j := by
  have ha' := ha.right
  have hb' := hb.right
  have hl := hf i j (by omega) hij (by omega) (ha.before j (by omega) hhi).le
  have hr := hg (k-(j+1)) (k-(i+1)) (by omega) (by omega) (by omega)
    (hb.before (k-(i+1)) (by omega) (by omega)).le
  rw [show k-(j+1)+1 = k-j by omega, show k-(i+1)+1 = k-i by omega] at hr
  unfold bindingCost
  linarith

lemma binding_falling (hf : FallingConvex f 1 (k-1)) (hg : FallingConvex g 1 (k-1))
    (ha : FirstMinimum f 1 (k-1) a) (hb : FirstMinimum g 1 (k-1) b) :
    FallingConvex (bindingCost f g k) (k-b) a :=
  fun _ _ hl hm hr _ => bind_diff hf hg ha hb hl hm hr

lemma capped_le (ha : FirstMinimum f 1 (k-1) a) (hi : 1 ≤ i)
    (hi' : i ≤ k-1) (h : min i a ≤ j) (hj : j ≤ a) : f j ≤ f i := by
  rcases le_total i a with hia|hai
  · rw [min_eq_left hia] at h
    exact ha.antitone hi h hj
  · rw [min_eq_right hai] at h
    rw [le_antisymm hj h]
    exact ha.le hi hi'

lemma bind_optimal (ha : FirstMinimum f 1 (k-1) a) (hb : FirstMinimum g 1 (k-1) b)
    (h : k < a+b) (hi : 1 ≤ i) (hj : 1 ≤ j) (hs : i+j ≤ k) :
    ∃ r, k-b ≤ r ∧ r ≤ a ∧ bindingCost f g k r ≤ f i + g j := by
  let r := max (k-b) (min i a)
  have ha' := ha.right
  have hb' := hb.right
  refine ⟨r,le_max_left _ _,by unfold r; omega,?_⟩
  exact add_le_add (capped_le ha hi (by omega) (le_max_right _ _) (by unfold r; omega))
    (capped_le hb hj (by omega) (by unfold r; omega) (by unfold r; omega))

/-- The unconstrained minima are used whenever possible. Otherwise
there is one binary search on the binding segment. -/
noncomputable def combineMin (f g : ℕ → ℝ) (k a b : ℕ) : ℕ × ℕ :=
  if a+b ≤ k then (a,b)
  else
    let r := firstMin (bindingCost f g k) (k-b) a
    (r,k-r)

theorem combineMin_correct (hf : FallingConvex f 1 (k-1)) (hg : FallingConvex g 1 (k-1))
    (ha : FirstMinimum f 1 (k-1) a) (hb : FirstMinimum g 1 (k-1) b) :
    BestPair f g k (combineMin f g k a b) := by
  have ha' := ha.right
  have hb' := hb.right
  rw [combineMin]
  split
  next h =>
    exact ⟨ha.left,hb.left,h,fun i j hi hj hs =>
      add_le_add (ha.le hi (by omega)) (hb.le hj (by omega))⟩
  next h =>
    let r := firstMin (bindingCost f g k) (k-b) a
    have hm : FirstMinimum (bindingCost f g k) (k-b) a r :=
      firstMin_correct (by omega) (binding_falling hf hg ha hb)
    have hl := hm.left
    have hr := hm.right
    change BestPair f g k (r,k-r)
    refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
    intro i j hi hj hs
    obtain ⟨s,hs₁,hs₂,hs₃⟩ := bind_optimal ha hb (by omega) hi hj hs
    exact (hm.le hs₁ hs₂).trans hs₃

noncomputable def pairMin (f g : ℕ → ℝ) (k : ℕ) : ℕ × ℕ :=
  combineMin f g k (firstMin f 1 (k-1)) (firstMin g 1 (k-1))

theorem pairMin_correct (hk : 2 ≤ k) (hf : FallingConvex f 1 (k-1))
    (hg : FallingConvex g 1 (k-1)) : BestPair f g k (pairMin f g k) :=
  combineMin_correct hf hg (firstMin_correct (by omega) hf) (firstMin_correct (by omega) hg)

end StructureCompetition.CubicMenus
