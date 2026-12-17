module

public import MAISO2Packing

@[expose] public section

/-! §3 converse for an actual within-graph CPT segment. A box of any
positive dimension contains such a segment, and one suffices for the
rate since the class is fixed. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}

variable {P H : Type} [Fintype P] [Fintype H] {W : H → Type} [∀ b, Fintype (W b)]
    {A : MatrixData K P W} {N : Family K} {δ ε ρ : ℝ}

def hasSegment (N : Family K) (ρ : ℝ) : Prop :=
  ∃ (i : G) (j : K i) (x : Table (K i)), x.val j+ρ ≤ 1 ∧
    ∀ y : Table (K i), (∀ k, k ≠ j → y.val k = x.val k) →
      x.val j ≤ y.val j → y.val j ≤ x.val j+ρ → y ∈ N i

omit [Fintype H] in
theorem robust_lower (hs : hasSegment N ρ) (hρ : 0 < ρ)
    (hd : 0 ≤ δ) (hz : ζ ∈ Ico (0:ℝ) (1/2)) (he : 0 < ε) (he' : ε ≤ (ρ/16)^2)
    (hr : R (experiment N A δ) ζ n ≤ ε) :
    Real.log (1/ε)/2 ≤ n * (1-2*ζ)^2 := by
  obtain ⟨i,j,x,hx,hseg⟩ := hs
  let m := ⌊ρ/(4*ε)⌋₊+1
  have hm : 0 < m := Nat.succ_pos _
  letI : NeZero m := ⟨hm.ne'⟩
  have hx0 : 0 ≤ x.val j := x.property.1 j
  have hbound (k : Fin m) : (k.val:ℝ)*(4*ε) ≤ ρ := by
    apply (le_div_iff₀ (by positivity : 0 < 4*ε)).mp
    have hk : k.val ≤ ⌊ρ/(4*ε)⌋₊ := Nat.le_of_lt_succ k.isLt
    exact (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
  let X : Fin m → Table (K i) := fun k =>
    ⟨fun r => if r = j then x.val j+(k.val:ℝ)*(4*ε) else x.val r,
      fun r => by
        change 0 ≤ if r = j then x.val j+(k.val:ℝ)*(4*ε) else x.val r
        split
        · positivity
        · exact x.property.1 r,
      fun r => by
        change (if r = j then x.val j+(k.val:ℝ)*(4*ε) else x.val r) ≤ 1
        split
        · linarith [hbound k]
        · exact x.property.2 r⟩
  have hj (k : Fin m) : (X k).val j = x.val j + (k.val:ℝ)*(4*ε) := if_pos rfl
  have hX (k : Fin m) : X k ∈ N i := by
    refine hseg (X k) (fun r hr => if_neg hr) ?_ ?_ <;> rw [hj]
    · exact le_add_of_nonneg_right (by positivity)
    · linarith [hbound k]
  have hd' (k l : Fin m) (hkl : k < l) : 4*ε ≤ dist (X k) (X l) := by
    apply le_trans _ (dist_le_pi_dist (X k).val (X l).val j)
    rw [hj,hj,Real.dist_eq]
    have he'' : (k.val:ℝ)+1 ≤ (l.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkl
    apply le_trans _ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_right he'' he.le]
  have hpack := packing_converse hd hz he i X hX (by
    intro k l hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact hd' k l h
    · rw [dist_comm]; exact hd' l k h) hr
  rw [Fintype.card_fin] at hpack
  have hm' : ρ/(4*ε) ≤ (m:ℝ) := by
    unfold m; push_cast; exact (Nat.lt_floor_add_one _).le
  have hg : ρ ≤ (m:ℝ)*(4*ε) := (div_le_iff₀ (by positivity : 0 < 4*ε)).mp hm'
  have he2 : 1/ε ≤ ((m:ℝ)/4)^2 := by
    apply (div_le_iff₀ he).mpr
    apply le_of_mul_le_mul_right _ he
    linarith only [he',pow_le_pow_left₀ hρ.le hg 2]
  have hlog := Real.log_le_log (by positivity) he2
  rw [Real.log_pow] at hlog
  rw [Nat.cast_ofNat] at hlog
  linarith

#print axioms robust_lower

end
end MAIS.O2.Radius
