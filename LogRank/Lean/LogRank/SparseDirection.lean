module

public import LogRank.SparseEdit
public import LogRank.Patch
public import LogRank.Recursion

/-! A conditional rank-block criterion allowing sparse arbitrary real
edits. The rank and the error budget in the local hypothesis use
the actual rank of the current subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Sparse

variable {X Y : Type} {S : Finset X} {T : Finset Y} {r g a b k : ℕ}

/-- Integer rank left after saving a fraction 1/g. -/
def retain (g r : ℕ) := (g-1)*r/g

theorem le_retain (hg : 0 < g) : k ≤ retain g r ↔ g*k+r ≤ g*r := by
  rw [retain,Nat.le_div_iff_mul_le hg,Nat.sub_mul,Nat.one_mul,Nat.mul_comm k g]
  have := Nat.le_mul_of_pos_left r hg
  omega

theorem retain_mono {u : ℕ} (hu : u ≤ r) : retain g u ≤ retain g r :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ hu)

theorem half_le_retain (hg : 0 < g) : r/2 ≤ retain (2*g) r := by
  apply (le_retain (Nat.mul_pos (by decide : 0 < 2) hg)).mpr
  have h := Nat.mul_le_mul_left g (Nat.mul_div_le r 2)
  rw [← Nat.mul_assoc,Nat.mul_comm g 2] at h
  rw [Nat.mul_assoc 2 g r]
  have := Nat.le_mul_of_pos_left r hg
  omega

theorem cross_retain (hg : 0 < g) : (r + retain (2*g) r)/2 ≤ retain (4*g) r := by
  have h₁ := (le_retain (r := r) (Nat.mul_pos (by decide : 0 < 2) hg)).mp le_rfl
  have h₂ := Nat.mul_le_mul_left (2*g) (Nat.mul_div_le (r + retain (2*g) r) 2)
  rw [← Nat.mul_assoc,show 2*g*2 = 4*g by ring,Nat.mul_add] at h₂
  apply (le_retain (Nat.mul_pos (by decide : 0 < 4) hg)).mpr
  rw [Nat.mul_assoc 2 g r] at h₁ h₂
  rw [Nat.mul_assoc 4 g r]
  omega

theorem ambient_subset (A : Finset ↥S) : ambient A ⊆ S := by
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_ambient.mp hx
  exact z.property

private def liftIndex (A : Finset ↥S) (z : ↥(ambient A)) : ↥A :=
  ⟨(mem_ambient.mp z.property).choose,(mem_ambient.mp z.property).choose_spec.1⟩

private theorem liftIndex_val (A : Finset ↥S) (z : ↥(ambient A)) :
    (liftIndex A z).val.val = z.val := (mem_ambient.mp z.property).choose_spec.2

theorem ambient_rank (M : Matrix X Y ℝ) (A : Finset ↥S) (B : Finset ↥T) :
    (M.submatrix (Subtype.val : ↥(ambient A) → X) (Subtype.val : ↥(ambient B) → Y)).rank ≤
      ((M.submatrix (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y)).submatrix
        (Subtype.val : ↥A → ↥S) (Subtype.val : ↥B → ↥T)).rank := by
  let N := (M.submatrix (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y)).submatrix
    (Subtype.val : ↥A → ↥S) (Subtype.val : ↥B → ↥T)
  have he : N.submatrix (liftIndex A) (liftIndex B) =
      M.submatrix (Subtype.val : ↥(ambient A) → X) (Subtype.val : ↥(ambient B) → Y) := by
    ext i j
    simp only [N,Matrix.submatrix_apply,liftIndex_val]
  rw [← he]
  exact Matrix.rank_submatrix_le _ _ _

/-- Direct subrectangle version, in the original row and column types. -/
theorem edit_inside (M : Matrix X Y ℝ) (S : Finset X) (T : Finset Y)
    (L : Matrix ↥S ↥T ℝ) (hr : 0 < r) (hg : 0 < g) (hb : 32*g*b ≤ r)
    (hM : (M.submatrix (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y)).rank ≤ r)
    (hL : g*L.rank+r ≤ g*r)
    (hs : r * nnz (M.submatrix (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y) - L) ≤
      b * (S.card * T.card)) :
    ∃ U ⊆ S, ∃ V ⊆ T, S.card ≤ 2 * U.card ∧ T.card ≤ 2^(64*g*b+1) * V.card ∧
      (M.submatrix (Subtype.val : ↥U → X) (Subtype.val : ↥V → Y)).rank ≤ retain (2*g) r := by
  obtain ⟨A,B,hA,hB,h⟩ := sparse_edit_drop _ L hr hg hb hM hL
    (by simpa only [Fintype.card_coe] using hs)
  rw [Fintype.card_coe] at hA hB
  refine ⟨ambient A,ambient_subset _,ambient B,ambient_subset _,?_,?_,
    (ambient_rank M A B).trans ((le_retain (Nat.mul_pos (by decide : 0 < 2) hg)).mpr h)⟩
  · simpa only [ambient,Finset.card_map] using hA
  simpa only [ambient,Finset.card_map] using hB

/-- Every subtable of rank u above half the ambient upper bound
contains a large rectangle where at most a b/u fraction of entries
need changing to reach rank at most (1−1/g)u. -/
def Edits (f : X → Y → Bool) (r a b g : ℕ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y),
    let u := (bitMatrix (block f S T)).rank
    r/2 < u → ∃ U ⊆ S, ∃ V ⊆ T, S.card ≤ 2^a*U.card ∧ T.card ≤ 2^a*V.card ∧
      ∃ L : Matrix ↥U ↥V ℝ, g*L.rank+u ≤ g*u ∧
        u * nnz (bitMatrix (block f U V) - L) ≤ b * (U.card * V.card)

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

omit [Fintype X] in
theorem Edits.extract (h : Edits f r a b g) (hg : 0 < g) (hb : 64*g*b ≤ r)
    (hf : (bitMatrix f).rank ≤ r) (S : Finset X) (T : Finset Y) :
    ∃ U ⊆ S, ∃ V ⊆ T, S.card ≤ 2^(a+(64*g*b+1)) * U.card ∧
      T.card ≤ 2^(a+(64*g*b+1)) * V.card ∧
      (bitMatrix (block f U V)).rank ≤ retain (2*g) r := by
  let u := (bitMatrix (block f S T)).rank
  by_cases h0 : r/2 < u
  · obtain ⟨A,hA,B,hB,hx,hy,L,hL,hs⟩ := h S T h0
    have hu : u ≤ r := (rank_pullInputs f (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y)).trans hf
    have hM : (bitMatrix (block f A B)).rank ≤ u :=
      rank_pullInputs (block f S T) (fun x : ↥A => ⟨x.val,hA x.property⟩)
        (fun y : ↥B => ⟨y.val,hB y.property⟩)
    have hb' : 32*g*b ≤ u := by
      rw [show 64*g*b = 2*(32*g*b) by ring] at hb
      omega
    obtain ⟨U,hU,V,hV,hu',hv',he⟩ := edit_inside (bitMatrix f) A B L
      (Nat.zero_lt_of_lt h0) hg hb' hM hL hs
    refine ⟨U,hU.trans hA,V,hV.trans hB,?_,?_,he.trans (retain_mono hu)⟩
    · rw [pow_add,Nat.mul_assoc]
      have hk : 2 ≤ 2^(64*g*b+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 1 _)
      exact hx.trans (Nat.mul_le_mul_left _ (hu'.trans (Nat.mul_le_mul_right _ hk)))
    rw [pow_add,Nat.mul_assoc]
    exact hy.trans (Nat.mul_le_mul_left _ hv')
  exact ⟨S,le_rfl,T,le_rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),(le_of_not_gt h0).trans (half_le_retain hg)⟩

theorem Edits.direction (h : Edits f r a b g) (hg : 0 < g) (hb : 64*g*b ≤ r)
    (hf : (bitMatrix f).rank ≤ r) :
    Direction f (retain (4*g) r) (2^(a+(64*g*b+1))) := by
  have hd := direction_of_rank_blocks (h.extract hg hb hf)
  exact hd.mono ((Nat.div_le_div_right (Nat.add_le_add_right hf _)).trans (cross_retain hg)) le_rfl

end LogRank.Sparse
