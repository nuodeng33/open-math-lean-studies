import JunctionRows

noncomputable section

namespace StarGlue

open Module

variable {d n : ℕ} {K I Z Z' : Type*} [Field K]

theorem change_leaves [Fintype Z] [Fintype Z'] (f : Z' ≃ Z) (h : Feasible K I Z) :
    Feasible K I Z' := by
  obtain ⟨a,b,hr,hs⟩ := h
  refine ⟨a ∘ f,b ∘ f,⟨fun z => hr.1 (f z), ?_⟩, ?_⟩
  · intro v
    exact (Equiv.sum_comp f (fun z => a z v • b z)).trans (hr.2 v)
  intro W L hL
  have hf : Subrep a b W (L ∘ f.symm) := by
    constructor
    · intro z
      obtain ⟨t,rfl⟩ := f.surjective z
      simpa [Function.comp_def] using hL.1 t
    · intro z
      obtain ⟨t,rfl⟩ := f.surjective z
      simpa [Function.comp_def] using hL.2 t
  rcases hs _ _ hf with h0|h1
  · left
    exact ⟨h0.1, fun z => by simpa using h0.2 (f z)⟩
  · right
    exact ⟨h1.1, fun z => by simpa using h1.2 (f z)⟩

theorem leaf_count (k : Fin d → ℕ) :
    Fintype.card (Leaves k) = (∑ i, k i) + 2*d := by
  unfold Leaves
  rw [Fintype.card_sigma]
  simp [Finset.sum_add_distrib,Nat.mul_comm]

theorem allocate (hd : 2 ≤ d) (hn : 2*d ≤ n) :
    ∃ k : Fin d → ℕ, Fintype.card (Leaves k) = n := by
  let t : Fin d := ⟨0, by omega⟩
  refine ⟨fun i => if i = t then n-2*d else 0, ?_⟩
  rw [leaf_count]
  simp [Nat.sub_add_cancel hn]

theorem required (hd : 0 < d) (hn : 0 < n) (h : Feasible K (Fin d) (Fin n)) :
    2 ≤ d ∧ 2*d ≤ n := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨a,b,hr,hs⟩ := h
  simpa using And.intro (centre_size hr hs) (size_bound hr hs)

variable (K) [CharZero K]

theorem sufficient (hd : 2 ≤ d) (hn : 2*d ≤ n) :
    Feasible K (Fin d) (Fin n) := by
  obtain ⟨k,hk⟩ := allocate hd hn
  exact change_leaves (Fintype.equivFinOfCardEq hk).symm (cyclic_feasible K k hd)

theorem star_iff (hd : 0 < d) (hn : 0 < n) :
    Feasible K (Fin d) (Fin n) ↔ 2 ≤ d ∧ 2*d ≤ n :=
  ⟨required hd hn, fun e => sufficient K e.1 e.2⟩

theorem first :
    Feasible K (Fin 2) (Fin 4) ∧ ¬ Feasible K (Fin 2) (Fin 3) ∧
       ¬ Feasible K (Fin 1) (Fin 4) := by
  rw [star_iff K (by decide) (by decide), star_iff K (by decide) (by decide),
    star_iff K (by decide) (by decide)]
  decide

theorem balanced (hd : 2 ≤ d) :
    Feasible K (Fin d) (Fin (4*d)) ∧ 12*d + 3*(4*d) = 24*d :=
  ⟨sufficient K hd (by omega),by omega⟩

theorem forty_eight :
    Feasible K (Fin 2) (Fin 8) ∧ 12 * 2 + 3 * 8 = 48 :=
  balanced K (d := 2) (by decide)

end StarGlue
