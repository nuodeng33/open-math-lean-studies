module

public import LogRank.RealCorrection

/-!
A rank correction and an explicit square-space defect give a
communication bound on any finite rectangular Boolean table.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weighted

open ProductGrowth Masking Matrix BinaryGrowth
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {b q m d : ℕ}
  {f : X → Y → Bool} {g : X → X → Bool} {L : Matrix X Y ℝ}

def bits (r m d b : ℕ) := costBits m b ((m+d+2)/b+1) (1+r+m)+1

theorem with_correction (L : Matrix X Y ℝ) (hm : L.rank ≤ m)
    (hd : defect (bitMatrix f-L) ≤ d) (hb : 0 < b) :
    Computes f (bits (bitMatrix f).rank m d b) := by
  let V := 1 ⊔ (columns f ⊔ space L)
  have ht : dim V ≤ 1+(bitMatrix f).rank+m := by
    rw [add_assoc]
    exact (dim_sup _ _).trans (Nat.add_le_add dim_one ((dim_sup _ _).trans
      (Nat.add_le_add (dim_columns _).le ((space_rank _).le.trans hm))))
  obtain ⟨E,he,hv⟩ := corrected f L
  have hL := (space_rank L).le.trans hm
  let q := (m+d+2)/b+1
  have hq : (dim (space L)+1)+(dim E+1) ≤ b*q := by
    have hs : m+d+2 < b*q := Nat.lt_mul_div_succ _ hb
    omega
  have hu := protocol (f := f) le_sup_left (le_sup_left.trans le_sup_right) hv hb hq
  refine hu.weaken (Nat.add_le_add_right ?_ _)
  unfold costBits
  apply Nat.add_le_add (by omega)
  exact Nat.mul_le_mul_right _ (height_mono ht)

theorem rectangular (f : X → Y → Bool) (L : Matrix X Y ℝ) (hb : 0 < b) :
    Computes f (bits (bitMatrix f).rank L.rank (defect (bitMatrix f-L)) b) :=
  with_correction L le_rfl le_rfl hb

omit [Fintype X] [Fintype Y] in
theorem defect_neg (A : Matrix X Y ℝ) : defect (-A) = defect A := by
  have he (M : Matrix X Y ℝ) : space (-M) ≤ space M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact (space M).neg_mem (show M.col y ∈ space M from
      Submodule.subset_span (Set.mem_range_self _))
  have ht : times (-A) (-A) = times A A := by ext; simp [times]
  have hv : space (-A) = space A :=
    le_antisymm (he _) (by simpa only [neg_neg] using he (-A))
  rw [defect,defect,ht,hv]

theorem defect_gram (a : I → X → ℝ) : defect (gram a) = 0 := by
  rw [defect,← gram_square,space_rank,Nat.sub_self]

theorem signed_gram {L : Matrix X X ℝ} {a : I → X → ℝ}
    (h : bitMatrix g - L = gram a ∨ L - bitMatrix g = gram a)
    (hm : L.rank ≤ m) (hb : 0 < b) :
    Computes g (bits (bitMatrix g).rank m 0 b) := by
  apply with_correction L hm _ hb
  rcases h with he|he
  · rw [he,defect_gram]
  rw [← defect_neg,neg_sub,he,defect_gram]

theorem inertia [DecidableEq X] (h : (bitMatrix g).IsHermitian) (hb : 0 < b) :
    Computes g (bits (bitMatrix g).rank (minority h) 0 b) := by
  obtain ⟨L,a,hl,he⟩ := correction h
  exact signed_gram he hl hb

end LogRank.Weighted
