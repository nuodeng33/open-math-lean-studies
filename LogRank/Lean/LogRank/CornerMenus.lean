module

public import LogRank.JensenMarks

/-! Exact protocols give the stronger global relative payment
as well as small directional packings. The reverse implication
does not require the potential to arise from a protocol. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {E : Pieces (colorMatrix f b) n}

theorem binary_test (he : Binary E) (hz : 0 < z) (hh : z ≤ 1/16) :
    Test f b z E.estimate := by
  have h : Relative (colorMatrix f b) n E.estimate :=
    ⟨fun _ _ => E.entropy,fun {_} _ _ _ _ => E.pay⟩
  refine ⟨hz,by linarith,by_relative h ⟨hz.le,by linarith⟩,?_,?_⟩
  · intro x x' y h₁ h₂
    rw [row_loss he,mark_off h₂,loss_off he _ h₁]
    exact (ent_bound (by linarith)).trans (by linarith)
  · intro x y y' h₁ h₂
    rw [col_loss he,mark_off h₂,loss_off he _ h₁]
    exact (ent_bound (by linarith)).trans (by linarith)

theorem binary_sparse (he : Binary E) (hn : 0 < n) (hz : 0 < z) :
    Sparse f b E.estimate z n := by
  obtain ⟨c,hc⟩ := code he hn
  constructor
  · intro y
    apply code_limited (fun x => c x y)
    intro x x' h₁ h₂ hh
    have hm : marks E x y = marks E x' y := by
      ext i
      rw [hc x y h₁,hc x' y h₂,hh]
    rw [row_loss he,hm,loss_self he]
    positivity
  · intro x
    apply code_limited (c x)
    intro y y' h₁ h₂ hh
    have hm : marks E x y = marks E x y' := by
      ext i
      rw [hc x y h₁,hc x y' h₂,hh]
    rw [col_loss he,hm,loss_self he]
    positivity

theorem from_tree (hc : Computes f d) (b : Bool) :
    ∃ T, Relative (colorMatrix f b) (2^d) T ∧
      ∀ z, 0 < z → z ≤ 1/16 → Test f b z T ∧ Sparse f b T z (2^d) := by
  obtain ⟨E,he⟩ := from_protocol hc b
  exact ⟨E.estimate,⟨fun _ _ => E.entropy,fun {_} _ _ _ _ => E.pay⟩,
    fun _ hz hh => ⟨binary_test he hz hh,binary_sparse he (Nat.two_pow_pos _) hz⟩⟩

theorem fits_of_tree (hc : Computes f d) : Fits f (2^d) := by
  intro b
  obtain ⟨T,_,ht⟩ := from_tree hc b
  exact ⟨1/16,T,ht _ (by norm_num) le_rfl⟩

theorem from_menu (h : MenuBound f b (2^d)) :
    Fits f (2^Panels.price (bitMatrix f).rank d) :=
  fits_of_tree (Panels.one_menu h)

theorem claim_iff_uniform : Claim ↔ Uniform := by
  refine ⟨fun h => ?_,Uniform.claim⟩
  obtain ⟨A,p,hp⟩ := claim_iff_polyCost.mp h
  exact ⟨A,p,fun _ _ _ _ _ _ f => fits_of_tree (hp _ _ f)⟩

end LogRank.Corners
