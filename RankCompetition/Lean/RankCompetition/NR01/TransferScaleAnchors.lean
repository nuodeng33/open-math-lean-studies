module

public import RankCompetition.NR01.TransferScaleBridge

/-! Off-diagonal orthogonality for three terms is a six-cycle
of bilinear constraints. One fixed coefficient-field profile
breaks the cycle into two branches with a common root. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n d : ℕ} {B : Pairing n d}

structure Plan (B : Pairing n d) where
  left : Fin 3 → Flat d
  right : Fin 3 → Flat d
  x : Fin 3 → Profile d
  y : Fin 3 → Profile d
  lgood : ∀ i, Good n (left i)
  rgood : ∀ i, Good n (right i)
  lx : ∀ i, x i ∈ left i
  ry : ∀ i, y i ∈ right i
  off : ∀ i j, i ≠ j → B.form (x i) (y j) = 0

lemma Approximates.enlarge {V W : Flat d} {x : Profile d} {a : ℕ → Profile d}
    (h : Approximates n V x a) (hs : V ≤ W) : Approximates n W x a :=
  ⟨fun m => ⟨hs (h.1 m).1,(h.1 m).2⟩,h.2⟩

namespace Plan

variable (P : Plan B)

lemma branch (hn : 0 < n) (h : Over n (P.x 0)) {i j : Fin 3}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    {R : Flat d} (hR : Good n R) (hr : P.y 0 ∈ R) :
    ∃ W ≤ R, P.y 0 ∈ W ∧ Good n W ∧
      ∀ a, Approximates n W (P.y 0) a →
        ∃ b c, Approximates n (P.left i) (P.x i) b ∧ Approximates n (P.right j) (P.y j) c ∧
          (∀ m, B.form (P.x 0) (c m) = 0) ∧ (∀ m, B.form (b m) (c m) = 0) ∧
            ∀ m, B.form (b m) (a m) = 0 := by
  let V := P.right j ⊓ LinearMap.ker (B.form (P.x 0))
  have hv : Good n V := (P.rgood j).cut hn (fun _ => B.known _ _ h)
  have hy : P.y j ∈ V := ⟨P.ry _,LinearMap.mem_ker.mpr (P.off _ _ hj.symm)⟩
  obtain ⟨U,hu,hx,hg,hf⟩ := B.bridge hn (P.lgood i) hv (P.lx i) hy (P.off _ _ hij)
  obtain ⟨W,hw,hr,ht,hh⟩ :=
    B.flip.bridge hn hR hg hr hx (P.off i 0 hi)
  refine ⟨W,hw,hr,ht,fun a ha => ?_⟩
  obtain ⟨b,hb,h₁⟩ := hh a ha
  obtain ⟨c,hc,h₂⟩ := hf b hb
  exact ⟨b,c,hb.enlarge hu,hc.enlarge inf_le_left,fun m => LinearMap.mem_ker.mp
    (hc.1 m).1.2,h₂,h₁⟩

theorem approximate (hn : 0 < n) (h : Over n (P.x 0)) :
    ∃ a b : Fin 3 → ℕ → Profile d,
      (∀ i, Approximates n (P.left i) (P.x i) (a i)) ∧
      (∀ i, Approximates n (P.right i) (P.y i) (b i)) ∧
      ∀ i j, i ≠ j → ∀ m, B.form (a i m) (b j m) = 0 := by
  obtain ⟨U,hu,h₁,hg,hf⟩ := P.branch hn h (i := 1) (j := 2)
    (by decide) (by decide) (by decide) (P.rgood 0) (P.ry 0)
  obtain ⟨V,hv,h₂,ht,hh⟩ := P.branch hn h (i := 2) (j := 1)
    (by decide) (by decide) (by decide) hg h₁
  obtain ⟨b₀,hb₀⟩ := ht _ h₂
  obtain ⟨a₁,b₂,ha₁,hb₂,e₀₂,e₁₂,e₁₀⟩ := hf _ (hb₀.enlarge hv)
  obtain ⟨a₂,b₁,ha₂,hb₁,e₀₁,e₂₁,e₂₀⟩ := hh _ hb₀
  let a₀ := fun _ : ℕ => P.x 0
  have ha₀ : Approximates n (P.left 0) (P.x 0) a₀ :=
    ⟨fun _ => ⟨P.lx 0,h⟩,tendsto_const_nhds⟩
  have hb₀' := hb₀.enlarge (hv.trans hu)
  refine ⟨![a₀,a₁,a₂],![b₀,b₁,b₂],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ha₀
    · exact ha₁
    exact ha₂
  · intro i
    fin_cases i
    · exact hb₀'
    · exact hb₁
    exact hb₂
  intro i j hne
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · exact e₀₁
  · exact e₀₂
  · exact e₁₀
  · exact (hne rfl).elim
  · exact e₁₂
  · exact e₂₀
  · exact e₂₁
  exact (hne rfl).elim

end Plan
end RankCompetition.NR01.Transfer.Scale
