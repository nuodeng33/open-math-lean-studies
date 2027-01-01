import PrismRows

noncomputable section
namespace Prism
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder I]
variable (g : I → V ≃ₗ[K] V)

/-- This is a condition only on the original puncture monodromies. -/
def simpleIn : Prop :=
  ∀ A : Submodule K V, A ≠ ⊥ → (∀ i x, x ∈ A → (g i).symm x ∈ A) → A = ⊤

def stable (N : Submodule K (I → V)) : Prop :=
  ∀ i v, v ∈ N → move g i v ∈ N

def seen (N : Submodule K (I → V)) : Submodule K V :=
  Submodule.span K {x | ∃ i v, v ∈ N ∧ hit g i v = x}

variable {N : Submodule K (I → V)}

theorem carry_hit (hs : stable g N) (i j : I) {v : I → V} (hv : v ∈ N) :
    hit g j v - (g i).symm (hit g j v) ∈ N.map (hit g i) := by
  have hr : row g j (hit g j v) ∈ N := by
    simpa [move] using N.sub_mem (hs j v hv) hv
  rcases lt_trichotomy i j with h|h|h
  · apply Submodule.mem_map.mpr
    refine ⟨_,hr,?_⟩
    change (g i).symm (row g j (hit g j v) i) = _
    simp [row,h.ne',not_lt_of_ge h.le]
  · subst j
    apply Submodule.mem_map.mpr
    refine ⟨v + move g i v,N.add_mem hv (hs i v hv),?_⟩
    rw [map_add]
    change hit g i v + (g i).symm (move g i v i) = _
    rw [move_self,map_neg,sub_eq_add_neg]
  · apply Submodule.mem_map.mpr
    refine ⟨_,N.neg_mem hr,?_⟩
    change (g i).symm (-row g j (hit g j v) i) = _
    simp [row,h.ne,h]

theorem carry (hs : stable g N) (i : I) {x : V} (hx : x ∈ seen g N) :
    x - (g i).symm x ∈ N.map (hit g i) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,v,hv,rfl⟩ := hy
    exact carry_hit g hs i j hv
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [map_smul,← smul_sub]
    exact Submodule.smul_mem _ _ hx

theorem everything (h : simpleIn g) (hs : stable g N) (hne : N ≠ ⊥) :
    seen g N = ⊤ := by
  apply h
  · intro e
    apply hne
    apply bot_unique
    intro v hv
    change v = 0
    funext i
    have hz : hit g i v ∈ seen g N := Submodule.subset_span ⟨i,v,hv,rfl⟩
    rw [e,Submodule.mem_bot] at hz
    change (g i).symm (v i) = 0 at hz
    exact (g i).symm.injective (hz.trans (map_zero _).symm)
  · intro i x hx
    obtain ⟨v,hv,e⟩ := Submodule.mem_map.mp (carry g hs i hx)
    have hsub : x - (g i).symm x ∈ seen g N := Submodule.subset_span ⟨i,v,hv,e⟩
    simpa using (seen g N).sub_mem hx hsub

theorem all_rows (h : simpleIn g) (hs : stable g N) (hne : N ≠ ⊥) :
    chord g ≤ N := by
  rw [chord,Submodule.span_le]
  rintro _ ⟨i,x,hx,rfl⟩
  obtain ⟨a,rfl⟩ := LinearMap.mem_range.mp hx
  have hg : g i a ∈ seen g N := by rw [everything g h hs hne]; exact Submodule.mem_top
  obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp (carry g hs i hg)
  rw [LinearEquiv.symm_apply_apply] at he
  change row g i (g i a - a) ∈ N
  rw [← he]
  simpa [move] using N.sub_mem (hs i v hv) hv

theorem irreducible (h : simpleIn g) :
    stable g (chord g) ∧
    ∀ P : Submodule K (I → V), P ≤ chord g → stable g P → P = ⊥ ∨ P = chord g := by
  refine ⟨fun i _ hv => chord_stable g i hv,?_⟩
  intro P hP hS
  by_cases e : P = ⊥
  · exact Or.inl e
  · exact Or.inr (le_antisymm hP (all_rows g h hS e))

end Prism
