module

public import FixedXC.Layout

/-! Normalize separately at every leaf index. The maximizing row depends
only on the dictionary and the region, never on the column being represented. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

variable {X : Type} {k : ℕ}

structure Peak (v w : X → ℝ) (tag : X → Fin k) (R : X → Prop) where
  scale : Fin k → ℝ
  rep : X → X
  pos : ∀ i, 0 < scale i
  inside : ∀ x, R x → R (rep x)
  same : ∀ x, R x → tag (rep x) = tag x
  eqn : ∀ x, R x → v (rep x) = w (rep x) * scale (tag x)
  bound : ∀ x, R x → v x ≤ w x * scale (tag x)

theorem peak [Fintype X] (v w : X → ℝ) (hv : ∀ x, 0 < v x) (hw : ∀ x, 0 < w x)
    (tag : X → Fin k) (R : X → Prop) : Nonempty (Peak v w tag R) := by
  classical
  let H (i : Fin k) := Finset.univ.filter fun x => R x ∧ tag x = i
  let f x := v x / w x
  have hs (i : Fin k) : ∃ c : ℝ, 0 < c ∧ (∀ x ∈ H i, f x ≤ c) ∧
      ∀ x ∈ H i, ∃ y ∈ H i, f y = c := by
    by_cases he : (H i).Nonempty
    · obtain ⟨y,hy,hy'⟩ := (H i).exists_max_image f he
      exact ⟨f y,div_pos (hv y) (hw y),hy',fun _ _ => ⟨y,hy,rfl⟩⟩
    · exact ⟨1,zero_lt_one,fun _ h => (he ⟨_,h⟩).elim, fun _ h => (he ⟨_,h⟩).elim⟩
  choose a ha hm hf using hs
  have hx (x) (h : R x) : x ∈ H (tag x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,rfl⟩
  have hr (x : X) : ∃ y, R x → R y ∧ tag y = tag x ∧ f y = a (tag x) := by
    by_cases hh : R x
    · obtain ⟨y,hy,hy'⟩ := hf _ x (hx x hh)
      exact ⟨y,fun _ => ⟨(Finset.mem_filter.mp hy).2.1,(Finset.mem_filter.mp hy).2.2,hy'⟩⟩
    · exact ⟨x,fun h => (hh h).elim⟩
  choose y hy using hr
  refine ⟨⟨a,y,ha,fun x h => (hy x h).1,fun x h => (hy x h).2.1,?_,?_⟩⟩
  · intro x h
    rw [mul_comm]
    exact (div_eq_iff (hw _).ne').mp (hy x h).2.2
  · intro x h
    rw [mul_comm]
    exact (div_le_iff₀ (hw x)).mp (hm _ _ (hx x h))

namespace Peak
variable {v w v' w' : X → ℝ} {tag : X → Fin k} {R : X → Prop}
  (L : Peak v w tag R) (H : Peak v' w' tag R)

def weight (x : X) := v x / L.scale (tag x)
def ratio (x : X) := L.weight x / w' (H.rep x)

theorem weight_pos (h : ∀ x, 0 < v x) (x : X) : 0 < L.weight x :=
  div_pos (h x) (L.pos _)

theorem ratio_pos (h : ∀ x, 0 < v x) (h' : ∀ x, 0 < w' x) (x : X) :
    0 < L.ratio H x := div_pos (L.weight_pos h _) (h' _)

theorem ratio_bound (h' : ∀ x, 0 < w' x) (x : X) (hx : R x) :
    L.ratio H x ≤ w x / w' (H.rep x) :=
  div_le_div_of_nonneg_right ((div_le_iff₀ (L.pos _)).mpr (L.bound x hx)) (h' _).le

theorem recover (a : Fin k → ℝ) (x : X) :
    L.weight x * (L.scale (tag x) * a (tag x)) = v x * a (tag x) := by
  rw [weight,← mul_assoc,div_mul_cancel₀ _ (L.pos _).ne']

theorem replace (h' : ∀ x, 0 < w' x) (a : Fin k → ℝ) (x : X) (hx : R x) :
    L.weight x * (H.scale (tag x) * a (tag x)) =
      L.ratio H x * (v' (H.rep x) * a (tag (H.rep x))) := by
  rw [ratio,H.same _ hx,H.eqn _ hx, mul_assoc (w' _),← mul_assoc _ (w' _), div_mul_cancel₀ _ (h' _).ne']

end Peak

end FixedXC.Power
