module

public import PolygonXC.Guard
public import PolygonXC.CycleLaw
public import PolygonXC.Transfer
public import PolygonXC.Patch

/-! Reversing the order and exchanging points and supporting lines reduce the
width and slope cases to the two estimates in the guard lemma. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC.Frame
variable {I K : Type} [LinearOrder I] [LinearOrder K] [Fintype K]
variable (q : Frame I K) (p : Axis I) (v : K → I)

def Scaled : Prop :=
  ∃ α : K → ℝ, (∀ i, 0 < α i) ∧
    ∀ i j a, q.EndAt i a → α i * p.d (v i) a ≤ α j * p.d (v j) a

omit [Fintype K] in
private theorem dual_guard
    (hx : ∀ i, Monotone (q.span p.x i)) (hs : ∀ i, Antitone (q.span p.s i))
    (hh : ∀ i, Antitone (q.area p i)) : ∃ W, q.rev.Law p.dual W := by
  have ex (i : Kᵒᵈ) (a : Fin 5) : q.rev.span p.dual.x i a = q.span p.s i a.rev :=
    q.rev_span p.s i a
  have es (i : Kᵒᵈ) (a : Fin 5) : q.rev.span p.dual.s i a = q.span p.x i a.rev :=
    q.rev_span p.x i a
  apply q.rev.guard_law p.dual
  · intro i a b hab
    rw [ex, ex]
    exact hs i (Fin.rev_le_rev.mpr hab)
  · right
    intro i a b hab
    rw [es, es]
    exact hx i (Fin.rev_le_rev.mpr hab)
  · intro i a b hab
    simp only [area, ex, es]
    rw [mul_comm, mul_comm (q.span p.s i b.rev)]
    exact hh i (Fin.rev_le_rev.mpr hab)

private theorem scale_forward
    (hv : ∀ i, q.Has i (v i)) (hx : ∀ i, Monotone (q.span p.x i))
    (hs : SameDirection (q.span p.s)) (hh : SameDirection (q.area p)) :
    q.Scaled p v := by
  obtain ⟨C,h⟩ := q.make_costs p v hv
  have goal : ∃ α : K → ℝ, (∀ i, 0 < α i) ∧ ∀ i j, α i ≤ C i j * α j := by
    by_cases h₁ : ∀ i, Monotone (q.area p i)
    · obtain ⟨_,hW⟩ := q.guard_law p hx hs h₁
      exact price_scaling C h.pos h.diag h.up h.down (h.price hW)
    have h₂ : ∀ i, Antitone (q.span p.s i) := by
      rcases hs with h₃|h₃
      · apply False.elim
        apply h₁
        intro i a b hab
        exact mul_le_mul (hx i hab) (h₃ i hab) (q.steep p i a).le (q.wide p i b).le
      · exact h₃
    obtain ⟨_,hW⟩ := q.dual_guard p hx h₂ (Or.resolve_left hh h₁)
    exact reverse_scaling C h.pos h.diag h.up h.down (q.cap p) (q.cap_pos p)
      (h.reverse_price hW)
  obtain ⟨α,hp,ha⟩ := goal
  refine ⟨α,hp,?_⟩
  intro i j a he
  calc
    _ ≤ C i j * α j * p.d (v i) a :=
      mul_le_mul_of_nonneg_right (ha i j) (p.nn _ _)
    _ = α j * (C i j * p.d (v i) a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.valid _ _ _ he) (hp _).le

omit [LinearOrder K] [Fintype K] in
private theorem rev_dir {f : K → Fin 5 → ℝ} {g : Kᵒᵈ → Fin 5 → ℝ}
    (h : SameDirection f) (e : ∀ i a, g i a = f i a.rev) : SameDirection g := by
  rcases h with h|h
  · right
    intro i a b hab
    rw [e,e]
    exact h i (Fin.rev_le_rev.mpr hab)
  · left
    intro i a b hab
    rw [e,e]
    exact h i (Fin.rev_le_rev.mpr hab)

theorem scale_all (hv : ∀ i, q.Has i (v i))
    (hx : SameDirection (q.span p.x)) (hs : SameDirection (q.span p.s))
    (hh : SameDirection (q.area p)) : q.Scaled p v := by
  rcases hx with hx|hx
  · exact q.scale_forward p v hv hx hs hh
  have ex (i : Kᵒᵈ) (a : Fin 5) : q.rev.span p.mirror.x i a = q.span p.x i a.rev :=
    q.rev_span p.x i a
  have es (i : Kᵒᵈ) (a : Fin 5) : q.rev.span p.mirror.s i a = q.span p.s i a.rev :=
    q.rev_span p.s i a
  have hxr (i : Kᵒᵈ) : Monotone (q.rev.span p.mirror.x i) := by
    intro a b hab
    rw [ex,ex]
    exact hx i (Fin.rev_le_rev.mpr hab)
  have ea (i : Kᵒᵈ) (a : Fin 5) : q.rev.area p.mirror i a = q.area p i a.rev := by
    simp only [area,ex,es]
  obtain ⟨α,hp,ha⟩ := q.rev.scale_forward p.mirror v
    (fun i => (q.rev_has _ _).mpr (hv i)) hxr (rev_dir hs es) (rev_dir hh ea)
  refine ⟨α,hp,?_⟩
  intro i j a he
  have h : q.rev.EndAt i a := by
    rcases he with h|h
    · exact Or.inr h
    · exact Or.inl h
  have hc := ha i j a h
  have ed (x y : I) : p.mirror.d x y = p.d x y := p.mirror_d x y
  rw [ed,ed] at hc
  exact hc

end PolygonXC.Frame
