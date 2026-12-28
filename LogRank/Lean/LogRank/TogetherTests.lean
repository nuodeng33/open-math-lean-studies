module

public import LogRank.EndpointEntropy

/-! On a common-color pair, the contribution from the other
color vanishes. Protocols give simultaneous sparse tests with
the same function for both colors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

variable {S : Potential X Y}

variable {P : ∀ b, Pieces (colorMatrix f b) n} {c : ℝ}

theorem both_sparse (hp : ∀ b, Binary (P b)) (hn : 0 < n) (hz : 0 < z) (b) :
    Sparse f b (both P c) z n := by
  have hs := binary_sparse (hp b) hn hz
  constructor
  · intro y A ha hv
    apply hs.rows y A ha
    intro i hi j hj hn h
    apply hv i hi j hj hn
    rw [row_both hp z i j y b,mark_off (show f i y ≠ !b by simp [ha _ hi]),
      mark_off (show f j y ≠ !b by simp [ha _ hj])]
    have he : loss (n := n) z 0 0 = 0 := by simp [loss,ent]
    rw [he,add_zero,← row_loss (hp b)]
    exact h
  · intro x A ha hv
    apply hs.cols x A ha
    intro i hi j hj hn h
    apply hv i hi j hj hn
    rw [col_both hp z x i j b,mark_off (show f x i ≠ !b by simp [ha _ hi]),
      mark_off (show f x j ≠ !b by simp [ha _ hj])]
    have he : loss (n := n) z 0 0 = 0 := by simp [loss,ent]
    rw [he,add_zero,← col_loss (hp b)]
    exact h

theorem ready_tree (hc : Computes f d) :
    ∃ T, Ready f T (8*((d:ℝ)+1)) ∧
      ∀ b z, 0 < z → Sparse f b T z (2^d) := by
  choose P hp using from_protocol hc
  have hh (b) : Relative (colorMatrix f b) (2^d) (P b).estimate :=
    ⟨fun _ _ => (P b).entropy,fun {_} _ _ _ _ => (P b).pay⟩
  have ht := combine (hh true) (hh false)
  refine ⟨both P (4*((d:ℝ)+1)),⟨ht,fun b z hz hs => ?_⟩,
    fun b _ h => both_sparse hp (Nat.two_pow_pos _) h b⟩
  have hv := hs.trans (step_range _).2
  refine ⟨hz,by linarith,by_controls (other ht b) ⟨hz.le,by linarith⟩,?_,?_⟩
  · intro x x' y ha hb
    rw [row_both hp z x x' y b,change hp z ha hb]
    exact small_entropy hz hs
  intro x y y' ha hb
  rw [col_both hp z x y y' b,change hp z ha hb]
  exact small_entropy hz hs

def Together :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool), let h := A*height (bitMatrix f).rank^p
    ∃ T, Ready f T (8*((h:ℝ)+1)) ∧
      ∀ b, Sparse f b T (step (bitMatrix f).rank) (2^h)

theorem claim_iff_together : Claim ↔ Together := by
  constructor
  · intro h
    obtain ⟨A,p,hp⟩ := claim_iff_polyCost.mp h
    refine ⟨A,p,fun X Y _ _ _ _ f => ?_⟩
    obtain ⟨T,ht,hs⟩ := ready_tree (hp _ _ f)
    exact ⟨T,ht,fun b => hs b _ (step_range _).1⟩
  rintro ⟨A,p,hp⟩
  apply Uniform.claim
  refine ⟨A,p,fun X Y _ _ _ _ f b => ?_⟩
  obtain ⟨T,ht,hs⟩ := hp _ _ f
  exact ⟨_,T,ht.test b _ (step_range _).1 le_rfl,hs b⟩

end LogRank.Corners
