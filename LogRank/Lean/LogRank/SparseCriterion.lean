module

public import LogRank.SparseStable

/-! A sparsely edited approximation criterion for the log-rank
conjecture. This proves an equivalence. The requisite approximations
are not assumed to exist unconditionally. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

namespace Sparse

variable {R a b g n H : ℕ}

/-- One choice of density, edit cost and fractional rank loss applies
to every table with rank from two up to the given cap. -/
def Rule (R a b g : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    2 ≤ (bitMatrix f).rank → (bitMatrix f).rank ≤ R → Witness f a b g

theorem Rule.stable (h : Rule R a b g) (hg : 0 < g)
    (hn : 2*g*(2*a+64*g*b+3) ≤ n) : StableRule R 0 n := by
  intro X Y _ _ f hf hs
  by_contra! hhigh
  by_cases hbig : 32*g*b ≤ (bitMatrix f).rank
  · exact stable_no_witness hs hg hhigh hbig hn (h _ _ f hhigh hf)
  have hsize := Nat.le_mul_of_pos_left (2*a+64*g*b+3) (Nat.mul_pos (by decide : 0 < 2) hg)
  have hdouble : 64*g*b = 2*(32*g*b) := by ring
  exact hhigh.not_ge (low_rank hs (by omega))

theorem stable_charge (ha : a ≤ H) (hb : b ≤ H) (hg : g ≤ H) (h : 0 < H) :
    2*g*(2*a+64*g*b+3) ≤ 138*H^3 := by
  have hs : H ≤ H^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ h
  have h₁ : 2*a ≤ 2*H^2 := Nat.mul_le_mul_left _ (ha.trans hs)
  have h₂ : 64*g*b ≤ 64*H^2 := by
    rw [Nat.mul_assoc,pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hg hb)
  have h₃ : 3 ≤ 3*H^2 := Nat.le_mul_of_pos_right _ (pow_pos h _)
  calc
    _ ≤ 2*H * (2*H^2+64*H^2+3*H^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hg) (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃)
    _ = _ := by ring

/-- The permitted edited rank is at most (1−1/g) times the original
rank, and at most a b/r fraction of positions may differ. All three
parameters are bounded by a common polynomial in log rank. -/
def PolyEdits : Prop :=
  ∃ A p : ℕ, ∀ R : ℕ, ∃ a b g : ℕ,
    0 < b ∧ 2 ≤ g ∧ a ≤ A*height R^p ∧ b ≤ A*height R^p ∧
    g ≤ A*height R^p ∧ Rule R a b g

theorem PolyEdits.claim (h : PolyEdits) : Claim := by
  obtain ⟨A,p,h⟩ := h
  apply (claim_iff_stable 0).mpr
  refine ⟨138*A^3,p*3,fun R => ?_⟩
  obtain ⟨a,b,g,hb,hg,ha,hb',hg',hr⟩ := h R
  apply hr.stable (by omega)
  have hk := stable_charge ha hb' hg' (hb.trans_le hb')
  rw [mul_pow,← pow_mul,← Nat.mul_assoc] at hk
  exact hk

/-- In the forward implication a monochromatic block already suffices.
Take no actual changes, unit edit budget and g=2. -/
theorem rule_of_covers {k : ℕ} (h : ∀ (X Y : Type) [Fintype X] [Fintype Y]
    (f : X → Y → Bool), (bitMatrix f).rank ≤ R → ∀ b, Covers f b (2^k)) :
    Rule R (k+1) 1 2 := by
  intro X Y _ _ f hr hf
  obtain ⟨S,_,T,_,hx,hy,b,hb⟩ :=
    large_block_of_covers (Nat.two_pow_pos _) (h _ _ f hf false) (h _ _ f hf true)
      Finset.univ Finset.univ
  rw [Finset.card_univ,← mul_two,← pow_succ] at hx hy
  refine ⟨S,T,hx,hy,bitMatrix (block f S T),?_,?_⟩
  · have hmono : (bitMatrix (block f S T)).rank ≤ b.toNat :=
      bit_block_rank (f := f) (b := b) (Subtype.val : ↥S → X)
        (Subtype.val : ↥T → Y) (fun i j => hb _ i.property _ j.property)
    have : b.toNat ≤ 1 := by cases b <;> decide
    omega
  simp [nnz]

end Sparse

theorem Claim.sparse_edits (h : Claim) : Sparse.PolyEdits := by
  obtain ⟨A,p,h⟩ := claim_iff_covers.mp h
  refine ⟨A+2,p,fun R => ?_⟩
  have hp : 1 ≤ height R^p := one_le_pow₀ (height_pos _)
  refine ⟨A*height R^p+1,1,2,by decide,le_rfl,?_,?_,?_,Sparse.rule_of_covers ?_⟩
  · rw [add_mul]; omega
  · rw [add_mul]; omega
  · rw [add_mul]; omega
  intro X Y _ _ f hf b
  exact (h _ _ f b).mono (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (height_mono hf) p)))

theorem claim_iff_sparse_edits : Claim ↔ Sparse.PolyEdits :=
  ⟨Claim.sparse_edits,Sparse.PolyEdits.claim⟩

end LogRank
