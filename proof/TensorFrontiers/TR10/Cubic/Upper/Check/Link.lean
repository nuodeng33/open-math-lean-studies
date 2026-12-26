module

public import TensorFrontiers.TR10.Cubic.Upper.Check.Build

/-! The marked link consists exactly of the rows selected by the oriented edge test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR10.Cubic.Upper.Check

variable {n m : ℕ} {f b : Edges n} {near : Near n}
    {F : Faces n m} {p : Fin m → Fin n → ℂ} {c : Fin m → ℂ}
    {T : Fin 4 → Fin n}

def vertex (hn : 12 ≤ n) (i : Fin 12) (d : ℕ) : Fin n :=
  corners hn (group i) (offset i d)

theorem vertex_tag (hn : 12 ≤ n) (i : Fin 12) (d : ℕ) :
    tag (vertex hn i d) = some (group i) := marked _ _ _

theorem vertex_ne (hn : 12 ≤ n) (i : Fin 12) {e d : ℕ} (he : e < 3) (hd : d < 3)
    (hne : e ≠ d) : vertex hn i e ≠ vertex hn i d := by
  intro h
  have hx := congrArg Fin.val ((triples hn).distinct (group i) h)
  simp only [offset] at hx
  omega

theorem hits_eq (hn : 12 ≤ n) (i : Fin 12) (T : Fin 4 → Fin n) :
    hits T i = true ↔ T 2 = vertex hn i 1 ∧ T 3 = vertex hn i 2 := by
  simp only [hits,Bool.and_eq_true,beq_iff_eq,vertex,corners,Fin.ext_iff]

theorem Row.location (h : Row T f b near) (hn : 12 ≤ n) (i : Fin 12) (d : ℕ)
    (hv : ∃ s, T s = vertex hn i d) :
    T 2 = vertex hn i d ∨ T 3 = vertex hn i d := by
  obtain ⟨s,hs⟩ := hv
  have he : tag (T s) = some (group i) := hs.symm ▸ vertex_tag _ _ _
  fin_cases s
  · cases h.left.symm.trans he
  · cases h.right.symm.trans he
  · exact Or.inl hs
  exact Or.inr hs

theorem no_reverse (hn : 12 ≤ n) (i : Fin 12) (ho : ordered T = true)
    (h₂ : T 2 = vertex hn i 2) (h₃ : T 3 = vertex hn i 1) : False := by
  simp only [ordered,h₂,h₃,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    vertex,corners,group,offset] at ho
  omega

theorem hits_support (hn : 12 ≤ n) (hc : Circuits θ F p c) {u : Fin m}
    (h : Row (F u) f b near) (i : Fin 12) :
    hits (F u) i = true ↔ p u (vertex hn i 1) ≠ 0 ∧ p u (vertex hn i 2) ≠ 0 := by
  rw [hits_eq hn]
  constructor
  · rintro ⟨h₂,h₃⟩
    rw [← h₂,← h₃]
    exact ⟨hc.incidence _ _,hc.incidence _ _⟩
  rintro ⟨h₁,h₂⟩
  have hn' := vertex_ne hn i (e := 1) (d := 2) (by decide) (by decide) (by decide)
  rcases h.location hn i 1 (support hc h₁) with h₃|h₃ <;>
    rcases h.location hn i 2 (support hc h₂) with h₄|h₄
  · exact (hn' (h₃.symm.trans h₄)).elim
  · exact ⟨h₃,h₄⟩
  · exact (no_reverse hn i h.order h₄ h₃).elim
  exact (hn' (h₃.symm.trans h₄)).elim

def link (F : Faces n m) (i : Fin 12) : Finset (Fin m) :=
  Finset.univ.filter fun u => hits (F u) i

theorem link_eq (hn : 12 ≤ n) {i : Fin 12} {u : Fin m} (hu : u ∈ link F i) :
    F u 2 = vertex hn i 1 ∧ F u 3 = vertex hn i 2 :=
  (hits_eq hn i _).mp (Finset.mem_filter.mp hu).2

theorem period_eq (F : Faces n m) (f : Edges n) (i : Fin 12) :
    (∑ u ∈ link F i, primaryEdge f (group i) (F u 1) (F u 0)) =
      ((∑ u, periodTerm F f i u : ℤ) : ℂ) := by
  simp [link,Finset.sum_filter,primaryEdge,periodTerm]

end TensorFrontiers.TR10.Cubic.Upper.Check
