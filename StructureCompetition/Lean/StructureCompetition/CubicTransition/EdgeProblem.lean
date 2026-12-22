module

public import StructureCompetition.CubicMenus.BottleneckEdges
public import StructureCompetition.Spacing.Linear

/-!
# From the finite cubic tests to the normalized integer grid

The endpoint flags are those of SPACING. Both wall positions are
allowed, hence a left or a right endpoint edge can have zero length.
-/
@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus

variable {n N : ℕ} {b t x y : ℝ} {s : Role}
variable {d k : ℕ → ℕ} {height scale : ℕ → ℝ}

noncomputable def index (n : ℕ) (x : ℝ) : Fin (n+1) :=
  ⟨min ⌊x*n⌋₊ n,Nat.lt_succ_of_le (min_le_right _ _)⟩

def mirror (p : Fin (n+1)) : Fin (n+1) :=
  ⟨n-p.val,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

noncomputable def edgeValue (b t : ℝ) (s : Role) (p q : Fin (n+1)) : ℝ :=
  if s.1 then endValue b t (mirror q)
  else if s.2 then endValue b t p else gapValue b t p q

noncomputable def edgeProblem (d k : ℕ → ℕ) (height scale : ℕ → ℝ) (t : ℝ) : Problem where
  k := k
  grid N := integerGrid (d N)
  cost N s x y := scale N * edgeValue (height N) t s (index (d N) x) (index (d N) y) ^ t

lemma index_ratio (hn : 0 < n) (p : Fin (n+1)) :
    index n ((p.val:ℝ)/n) = p := by
  have h : (0:ℝ) < n := by positivity
  apply Fin.ext
  change min ⌊(p.val:ℝ) / n * n⌋₊ n = _
  rw [div_mul_cancel₀ _ h.ne',Nat.floor_natCast,min_eq_left (Nat.le_of_lt_succ p.isLt)]

lemma ratio_index (hn : 0 < n) (hx : x ∈ integerGrid n) :
    ((index n x).val:ℝ) / n = x := by
  obtain ⟨i,hi,rfl⟩ := mem_integerGrid.mp hx
  have hh := index_ratio hn ⟨i,by omega⟩
  change index n ((i:ℝ)/n) = _ at hh
  rw [hh]

lemma index_lt_index (hn : 0 < n) (hx : x ∈ integerGrid n) (hy : y ∈ integerGrid n)
    (hxy : x < y) : index n x < index n y := by
  by_contra! h
  have hh := div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (Fin.mk_le_mk.mp h)) (Nat.cast_nonneg (α := ℝ) n)
  change ((index n y).val:ℝ)/n ≤ ((index n x).val:ℝ)/n at hh
  rw [ratio_index hn hx,ratio_index hn hy] at hh
  exact hxy.not_ge hh

theorem edge_facts (hd : 0 < d N) (h : (edgeProblem d k height scale t).Edge N s x y) (hx : x < y) :
    ((index (d N) x).val:ℝ) / d N = x ∧ ((index (d N) y).val:ℝ) / d N = y ∧
    index (d N) x < index (d N) y ∧
    (s.1 = true → x = 0) ∧ (s.2 = true → y = 1) ∧ ¬(s.1 = true ∧ s.2 = true) := by
  obtain ⟨M,hM,i,hi,rfl,rfl,rfl⟩ := h
  have h₁ : M.node i ∈ integerGrid (d N) := hM.2.2 i (by omega)
  have h₂ : M.node (i+1) ∈ integerGrid (d N) := hM.2.2 (i+1) (by omega)
  have hpos : 1 ≤ M.r := hM.1
  refine ⟨ratio_index hd h₁,ratio_index hd h₂,index_lt_index hd h₁ h₂ hx,?_,?_,?_⟩
  · simp only [role,decide_eq_true_eq]
    rintro rfl
    exact M.left
  · simp only [role,decide_eq_true_eq]
    rintro rfl
    exact M.right
  · simp only [role,decide_eq_true_eq]
    omega

end StructureCompetition.CubicTransition
