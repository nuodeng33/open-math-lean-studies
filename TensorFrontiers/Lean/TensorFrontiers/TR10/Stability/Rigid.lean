module

public import TensorFrontiers.TR10.Stability.Basic

/-! Rigidity is preserved by the direct sum with one independent unit cube. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR10.Stability

open Cubic

variable {ι κ : Type}

/-- The old block of a slice combination is a slice combination of the original
cubic. The mixed block vanishes, separating the two possible supports. -/
private theorem slice_blocks [Fintype ι] {T : Cube ι}
    {Q : ι ⊕ Unit → ι ⊕ Unit → ℂ} (hQ : Q ∈ Submodule.span ℂ (Set.range (addOne T))) :
    (fun i j => Q (.inl i) (.inl j)) ∈ Submodule.span ℂ (Set.range T) ∧
      ∀ i, Q (.inl i) (.inr ()) = 0 := by
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hQ
  rw [Fintype.sum_sum_type]
  constructor
  · apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨fun i => u (.inl i), ?_⟩
    funext i j
    simp [Finset.sum_apply, addOne]
  · intro i
    simp [Finset.sum_apply, addOne]

private theorem old_direction {p : κ → ι → ℂ} {v : ι ⊕ Unit → ℂ} {t : κ} {a : ℂ}
    (ha : (fun i => v (.inl i)) = a • p t) (hz : v (.inr ()) = 0) :
    v = a • extendPoints p (.inl t) := by
  funext i
  rcases i with i | ⟨⟩
  · exact congrFun ha i
  · simp [extendPoints, hz]

private theorem new_direction (p : κ → ι → ℂ) {v : ι ⊕ Unit → ℂ}
    (hz : ∀ i, v (.inl i) = 0) :
    v = v (.inr ()) • extendPoints p (.inr ()) := by
  funext i
  rcases i with i | ⟨⟩ <;> simp [extendPoints, hz]

private theorem cubes_old [Fintype κ] (w : κ ⊕ Unit → ℂ) (p : κ → ι → ℂ) (i j k : ι) :
    cubes w (extendPoints p) (.inl i) (.inl j) (.inl k) =
      cubes (fun t => w (.inl t)) p i j k := by
  simp [cubes, tri, Fintype.sum_sum_type, extendPoints]

/-- Adjoining a disjoint unit cube adds a projective point and a pivot, while
every relation among the extended cubes has zero coefficient at the new point. -/
theorem rigid_add [Fintype ι] [Fintype κ] [DecidableEq κ]
    {T : Cubic.Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ} (h : Cubic.Rigid T p c) :
    Cubic.Rigid (addOne T) (extendPoints p) (extendWeights c) where
  full := by
    obtain ⟨row, col, hd⟩ := h.full
    let r : κ ⊕ Unit → ι ⊕ Unit := Sum.map row id
    let s : κ ⊕ Unit → (ι ⊕ Unit) × (ι ⊕ Unit) :=
      Sum.elim (fun t => (.inl (col t).1, .inl (col t).2)) (fun _ => (.inr (), .inr ()))
    refine ⟨r, s, ?_⟩
    have he : (Matrix.of fun i j => addOne T (r i) (s j).1 (s j).2) =
        Matrix.fromBlocks (Matrix.of fun i j => T (row i) (col j).1 (col j).2)
          0 0 (1 : Matrix Unit Unit ℂ) := by
      apply Matrix.ext
      rintro (i | ⟨⟩) (j | ⟨⟩) <;> rfl
    rw [he, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact hd
  nonzero := by
    rintro (t | ⟨⟩) hz
    · exact h.nonzero t (funext fun i => congrFun hz (.inl i))
    · exact one_ne_zero (congrFun hz (.inr ()) : (1 : ℂ) = 0)
  points := by
    intro v _ hv
    obtain ⟨hl, hm⟩ := slice_blocks hv
    by_cases hz : (fun i => v (.inl i)) = 0
    · exact ⟨.inr (), _, new_direction p (fun i => congrFun hz i)⟩
    obtain ⟨t, a, ha⟩ := h.points _ hz hl
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact ⟨.inl t, a, old_direction ha ((mul_eq_zero.mp (hm i)).resolve_left hi)⟩
  tangent := by
    rintro (t | ⟨⟩) v hv
    · obtain ⟨hl, hm⟩ := slice_blocks hv
      obtain ⟨a, ha⟩ := h.tangent t (fun i => v (.inl i)) hl
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (h.nonzero t)
      have he : p t i * v (.inr ()) = 0 := by simpa [extendPoints] using hm i
      exact ⟨a, old_direction ha ((mul_eq_zero.mp he).resolve_left hi)⟩
    · refine ⟨_, new_direction p ?_⟩
      intro i
      simpa [extendPoints] using (slice_blocks hv).2 i
  unique := by
    intro w hw
    have hl : cubes (fun t => w (.inl t)) p = 0 := by
      funext i j k
      rw [← cubes_old w p, hw]
      rfl
    obtain ⟨a, ha⟩ := h.unique _ hl
    refine ⟨a, ?_⟩
    funext t
    rcases t with t | ⟨⟩
    · exact congrFun ha t
    · have he := congrFun (congrFun (congrFun hw (.inr ())) (.inr ())) (.inr ())
      simpa [cubes, tri, Fintype.sum_sum_type, extendPoints, extendWeights] using he
  outside := by
    intro w hw
    apply h.outside (fun t => w (.inl t))
    funext i j k
    rw [← cubes_old w p, hw]
    rfl

end TensorFrontiers.TR10.Stability
