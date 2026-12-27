module

public import LogRank.BlockEdge

/-!
Transport scores on arbitrary rectangles when a weight on a
subtable is extended to the full table with zeros.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Coupling

open LogRank.Positive Finset
variable {X Y : Type} {A : Finset X} {D : Finset Y}

open scoped Classical in
def inside (A S : Finset X) : Finset ↥A := univ.filter (fun x => x.val ∈ S)

theorem sum_inside [Fintype X] (u : X → ℝ) (S : Finset X) (h : ∀ x, x ∉ A → u x = 0) :
    ∑ x ∈ S, u x = ∑ x ∈ inside A S, u x.val := by
  classical
  have he : ∑ x ∈ S, u x = ∑ x, if x ∈ S then u x else 0 := by
    rw [← sum_filter]
    simp
  rw [he,inside,sum_filter]
  rw [← Finset.sum_subtype A (p := fun x => x ∈ A) (fun _ => Iff.rfl)
    (fun x => if x ∈ S then u x else 0)]
  exact (sum_subset (subset_univ _) fun x _ hx => by simp [h x hx]).symm

theorem local_box [Fintype X] [Fintype Y] (w : X → Y → ℝ) (v : ↥A → ↥D → ℝ)
    (hr : ∀ x y, x ∉ A → w x y = 0) (hc : ∀ x y, y ∉ D → w x y = 0)
    (he : ∀ (x : ↥A) (y : ↥D), w x.val y.val = v x y) (S : Finset X) (T : Finset Y) :
    box w S T = box v (inside A S) (inside D T) := by
  unfold box
  rw [sum_inside (A := A) (fun x => ∑ y ∈ T, w x y) S
    (fun x hx => sum_eq_zero fun y _ => hr x y hx)]
  apply sum_congr rfl
  intro x _
  rw [sum_inside (A := D) (w x.val) T (hc x.val)]
  exact sum_congr rfl fun y _ => he x y

open scoped Classical in
def extend (v : ↥A → ↥D → ℝ) (x : X) (y : Y) : ℝ :=
  if hx : x ∈ A then (if hy : y ∈ D then v ⟨x,hx⟩ ⟨y,hy⟩ else 0) else 0

theorem extend_row (v : ↥A → ↥D → ℝ) (x : X) (y : Y) (hx : x ∉ A) :
    extend v x y = 0 := by simp [extend,hx]

theorem extend_col (v : ↥A → ↥D → ℝ) (x : X) (y : Y) (hy : y ∉ D) :
    extend v x y = 0 := by simp [extend,hy]

theorem extend_in (v : ↥A → ↥D → ℝ) (x : ↥A) (y : ↥D) :
    extend v x.val y.val = v x y := by simp [extend]

variable [Fintype X] [Fintype Y]

theorem extend_mass (v : ↥A → ↥D → ℝ) : mass (extend v) = mass v := by
  rw [mass,local_box _ v (extend_row _) (extend_col _) (extend_in _)]
  simp [inside,mass]

theorem extend_quiet (f : X → Y → Bool) {v : ↥A → ↥D → ℝ} {H : ℕ}
    (h : Quiet (block f A D) H v) : Quiet f H (extend v) := by
  intro b S T
  have hx : ∀ x y, x ∉ A → reward H f b (extend v) x y = 0 :=
    fun x y he => by rw [reward,extend_row v _ _ he,zero_mul]
  have hy : ∀ x y, y ∉ D → reward H f b (extend v) x y = 0 :=
    fun x y he => by rw [reward,extend_col v _ _ he,zero_mul]
  have he (x : ↥A) (y : ↥D) :
      reward H f b (extend v) x.val y.val = reward H (block f A D) b v x y := by
    rw [reward,extend_in]; rfl
  rw [local_box _ _ hx hy he,extend_mass]
  exact h _ _ _

end LogRank.Coupling
