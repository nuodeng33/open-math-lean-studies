module

public import FixedXC.SpatialWeakCharts
public import FixedXC.SpatialCentres

/-! Exact extensions from signed rank-four rectangles of either
orientation. Each piece is padded by zeros. Overlap is allowed when
the pieces add to the given slacks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Spatial

open PolygonXC

variable {n m d q t r : ℕ} {I J T : Type} {M : I → J → ℝ}

/-- The chart need only contain the nonzero rows. Its coordinates
and ordering are independent of those of all other charts. -/
def RowPiece (M : I → J → ℝ) (t : ℕ) : Prop :=
  ∃ (e : Fin t → I) (Q : Fin t → Row 4), (∀ i, i ∉ Set.range e → ∀ j, M i j = 0) ∧
    WeakOrder Q ∧ (∀ i j, 0 ≤ M (e i) j) ∧ ∀ j, ∃ c, ∀ i, M (e i) j = eval (Q i) c

/-- Transposition is chosen independently in each rectangle. -/
def WeakPiece (M : I → J → ℝ) (t : ℕ) : Prop :=
  RowPiece M t ∨ RowPiece (Function.swap M) t

def pieceCost (t : ℕ) : ℝ := min (t : ℝ) (336 * Real.sqrt ↑(t-1) + 10)

theorem pad_width (e : Fin t → I) (hz : ∀ i, i ∉ Set.range e → ∀ j, M i j = 0)
    (h : Width (M ∘ e) r) : Width M r := by
  classical
  obtain ⟨U,hu,hv⟩ := h
  let V i := if hi : i ∈ Set.range e then U (Classical.choose hi) else 0
  refine ⟨V,fun i k => ?_,fun j => ?_⟩
  · unfold V
    split
    · exact hu _ _
    · exact le_rfl
  obtain ⟨c,hc,he⟩ := hv j
  refine ⟨c,hc,fun i => ?_⟩
  unfold V
  split
  · next hi =>
      have h := he (Classical.choose hi)
      rw [Function.comp_apply,Classical.choose_spec hi] at h
      exact h
  · next hi => simp [hz _ hi j]

/-- A residual supported on q exceptional rows costs at most q. -/
theorem exceptional_rows (e : Fin q → I) (hz : ∀ i, i ∉ Set.range e → ∀ j, M i j = 0)
    (hp : ∀ i j, 0 ≤ M (e i) j) : Width M q := by
  apply pad_width e hz
  refine ⟨fun i a => if i = a then 1 else 0,?_,fun j => ?_⟩
  · intro i a
    by_cases h : i = a <;> simp [h]
  exact ⟨_,fun i => hp i j,fun i => by simp [ite_mul]⟩

theorem swap_width (h : Width (Function.swap M) r) : Width M r := by
  obtain ⟨U,hu,hv⟩ := h
  choose V hV he using hv
  exact ⟨V,hV,fun j => ⟨U j,hu j,fun i =>
    (he i j).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)⟩⟩

theorem RowPiece.width (h : RowPiece M t) :
    ∃ r : ℕ, (r : ℝ) ≤ pieceCost t ∧ Width M r := by
  obtain ⟨e,Q,hz,hQ,hp,hc⟩ := h
  rcases le_total (t : ℝ) (336 * Real.sqrt ↑(t-1) + 10) with h | h
  · exact ⟨t,by rw [pieceCost,min_eq_left h],exceptional_rows e hz hp⟩
  obtain ⟨r,hr,hw⟩ := weak_matrix hQ (Matrix.of (M ∘ e)) hp hc
  exact ⟨r,by rwa [pieceCost,min_eq_right h],pad_width e hz hw⟩

theorem WeakPiece.width (h : WeakPiece M t) :
    ∃ r : ℕ, (r : ℝ) ≤ pieceCost t ∧ Width M r := by
  rcases h with h | h
  · exact h.width
  obtain ⟨r,hr,hw⟩ := h.width
  exact ⟨r,hr,swap_width hw⟩

theorem piece_sum (s : Finset T) (A : T → Fin n → J → ℝ) (size : T → ℕ)
    (h : ∀ a ∈ s, WeakPiece (A a) (size a)) :
    ∃ r : ℕ, (r : ℝ) ≤ ∑ a ∈ s, pieceCost (size a) ∧
      Width (fun i j => ∑ a ∈ s, A a i j) r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,by simp,fun _ _ => 0,fun _ _ => le_rfl,fun _ => ⟨0,fun _ => le_rfl,?_⟩⟩
    simp
  | @insert a s ha ih =>
    obtain ⟨k,hk,hw⟩ := (h a (Finset.mem_insert_self _ _)).width
    obtain ⟨l,hl,hv⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    simp only [Finset.sum_insert ha]
    exact ⟨k+l,by push_cast; exact add_le_add hk hl,width_add hw hv⟩

theorem rectangle_width {B : Fin n → J → ℝ} (s : Finset T) (A : T → Fin n → J → ℝ)
    (size : T → ℕ) (h : ∀ a ∈ s, WeakPiece (A a) (size a))
    (D : Fin n → J → ℝ) (hd : Width D q)
    (he : ∀ i j, B i j = D i j + ∑ a ∈ s, A a i j) :
    ∃ r : ℕ, (r : ℝ) ≤ q + ∑ a ∈ s, pieceCost (size a) ∧ Width B r := by
  obtain ⟨k,hk,hw⟩ := piece_sum s A size h
  rw [show B = _ from funext fun i => funext (he i)]
  exact ⟨q+k,by push_cast; exact add_le_add le_rfl hk,width_add hd hw⟩

/-- A finite inequality presentation suffices, including lower-dimensional
hulls in arbitrary ambient dimension. The residual can be the zero matrix,
exceptional rows, or any other block of known width. -/
theorem rectangle_extension {p : Fin n → Point d}
    {S : AffineSubspace ℝ (Point d)} {f : Fin m → Point d →ₗ[ℝ] ℝ} {b : Fin m → ℝ}
    (hn : 0 < n) (hp : Presented (convexHull ℝ (Set.range p)) S f b)
    (s : Finset T) (A : T → Fin n → Fin m → ℝ) (size : T → ℕ)
    (h : ∀ a ∈ s, WeakPiece (A a) (size a)) (D : Fin n → Fin m → ℝ) (hd : Width D q)
    (he : ∀ i j, f j (p i) + b j = D i j + ∑ a ∈ s, A a i j) :
    ∃ r : ℕ, (r : ℝ) ≤ q + ∑ a ∈ s, pieceCost (size a) ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by
  obtain ⟨r,hr,hw⟩ := rectangle_width (B := fun i j => f j (p i) + b j) s A size h D hd he
  exact ⟨r,hr,from_vertices hn hp hw⟩

end FixedXC.Spatial
