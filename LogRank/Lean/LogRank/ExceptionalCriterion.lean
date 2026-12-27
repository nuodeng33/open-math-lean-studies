module

public import LogRank.ProductIncrement

/-!
A low-rank strip or simultaneous near-maximal product increments
outside a single small subspace. The control functions are arbitrary
and the exceptional space can depend on them.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exceptional

open ProductGrowth Relations Matrix

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {P : Space X} {H a d : ℕ}

/-- The same exceptional subspace must work for every encoded U.
At H = 1 the right side of the incremental inequality is just
required to add something. -/
def Outside (V P : Space X) (H : ℕ) : Prop :=
  ∃ B ≤ V, H*dim B < dim V ∧ ∀ U ≤ V, 0 < dim U → B ⊓ U = ⊥ → Encoded U H →
    H*(dim V*dim U) < H*extra V P U + dim V*dim U

theorem Locked.outside [Nonempty X] (hl : Locked f (budget H) (cost H))
    (hh : height (bitMatrix f).rank ≤ H) (hr : budget H ≤ (bitMatrix f).rank)
    (hP : Encoded P H) (h₁ : 1 ≤ P) : Outside (columns f) P H := by
  classical
  let V := columns f
  let E := overhead V (P^length H)
  have hV : dim V = (bitMatrix f).rank := dim_columns _
  have hp := (height_pos _).trans_le hh
  have hn := budget_bound hp
  have hK := hh.trans (show H ≤ budget H by omega)
  have hE : dim E ≤ 2^(512*H^2) := overhead_cost hP hp (by rw [hV]; exact hh)
  obtain ⟨A,hA,hth⟩ := thick_set E (overhead_one _ (unit_power h₁ _))
  let _ := hA.to_subtype
  let l := (Subtype.val : ↥A → X)
  have hfull (W : Space ↥A) (hw : 0 < dim W) (hs : W ≤ pull l E) (he : Encoded W (budget H)) :
      budget H * dim V * dim W <
        budget H * dim (pull l V * W) + 2*dim V*dim W := by
    rw [hV]
    exact hl.expands hK hth hE hw hs he
  have hp₀ : 1 ≤ pull l P := (pull_one l).ge.trans (pull_le h₁)
  obtain ⟨j,hj,hstep⟩ := choose_power (hP.restrict l) hp₀ hp
  let S := pull l P ^ j
  have hs : 0 < dim S := dim_pos (unit_power hp₀ _)
  have he : Encoded S (21*H) := encoded_power (hP.restrict l) hj.le
  have hse : S ≤ pull l E := le_sup_left.trans (lift_product l h₁ (le_refl V) hj.le)
  have hex := hfull S hs hse (he.mono (by omega))
  obtain ⟨B,hB,hb,hmax⟩ := maximum l S V (4*H)
  have hsize := exceptional_bound hp (le_rfl : 64*H^2 ≤ budget H) (hr.trans hV.ge) hex
    (hb.account hB)
  refine ⟨B,hB,hsize,fun U hu hd hdis henc => ?_⟩
  have hfast := lt_of_not_ge (hmax U hu hd hdis)
  have hlayer : Encoded (layer l S U) (budget H) :=
    (he.layer (henc.restrict l)).mono hn
  have hlp : 0 < dim (layer l S U) :=
    hs.trans_le (ProductGrowth.mono le_sup_left)
  have hex' := hfull _ hlp (lift_product l h₁ hu hj.le) hlayer
  exact block_bound hp (le_rfl : 64*H^2 ≤ budget H) (hr.trans hV.ge) hd hfast hex'
    (layer_upper l V U h₁ j) hstep

theorem outside_of_stable (hs : Stable f d a)
    (hh : height (bitMatrix f).rank ≤ H) (hr : budget H ≤ (bitMatrix f).rank)
    (ha : 2*budget H*(cost H+1) ≤ a)
    (hP : Encoded P H) (h₁ : 1 ≤ P) : Outside (columns f) P H := by
  have hp := (height_pos _).trans_le hh
  have hb : 2 ≤ budget H := by have := budget_bound hp; omega
  let _ := hs.left
  exact (locked_of_stable hs (hb.trans hr) (by omega) ha).outside hh hr hP h₁

end LogRank.Exceptional
