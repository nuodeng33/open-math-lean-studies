module

public import LogRank.TorchGain

/-! One rank chart and one extension serve every repetition count and
every subsequent temperature, including singular tables. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Torch

open Finset Matrix LogRankConjecture Angle Compression Real

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {n r : ℕ} {t c : ℝ} {z : X → Z → ℝ} {f : X → Y → Bool} {w : Bool}
    {P : X → Finset Y}

/-- The factorization reads the opposite-color indicator on all rows.
At every marked entry the corresponding directional price is exponentially
small in the number of repetitions. -/
theorem start (hf : (commMatrix f).rank ≤ r) (hn : 2 ≤ n) (hr : r+1 ≤ n)
    (ht : 0 ≤ t) (hc : 1 ≤ 4*c)
    (hp : ∀ x, ∀ y ∈ P x, f x y = w ∧
      Separates (kernel t z) x (fun i => signedBit (f i y)) c) :
    ∃ (I : Type) (_ : Fintype I) (F : Matrix X I ℝ) (V : Y → I → ℝ) (z' : X → Z ⊕ I → ℝ),
      Fintype.card I ≤ n ∧ (∀ i, en (z' i) ≤ en (z i)+1) ∧ (∀ y, en (V y) ≤ n) ∧
      (∀ i y, F i ⬝ᵥ V y = if f i y = w then 0 else 1) ∧
      ∀ (m : ℕ) (a : ℝ), (m:ℝ)*t+1 ≤ a →
        ∃ A, Fit z' a F A ∧ (∀ x, (bill z' a A x).trace ≤ (n:ℝ)^4) ∧
          ∀ x, ∀ y ∈ P x, (2:ℝ)^m*(V y ⬝ᵥ bill z' a A x *ᵥ V y) ≤ (n:ℝ)^4 := by
  obtain ⟨I,inst,F,V,hi,hf',hv,he⟩ := coordinates hf hr w
  refine ⟨I,inst,F,V,extend z F n,hi,energy hn hf',hv,he,?_⟩
  intro m a ha
  have ha' : 1 ≤ a := (le_add_of_nonneg_left (by positivity)).trans ha
  have hb : 1 ≤ a-m*t := by linarith only [ha]
  obtain ⟨A,hA⟩ := exists_fit hn ha' z F
  obtain ⟨B,hB⟩ := exists_fit hn hb z F
  refine ⟨A,hA,trace_bound hn ha' hA hi hf',?_⟩
  intro x y hy
  obtain ⟨hw,hs⟩ := hp x y hy
  have hz (i : X) (h : signedBit (f i y) = signedBit (f x y)) : (F *ᵥ V y) i = 0 := by
    change F i ⬝ᵥ V y = 0
    rw [he,ite_eq_left (((signed_inj _ _).mp h).trans hw)]
  exact (repeat_gain ht hc ha (separated hs ht F n) hA hB hz).trans
    (anchor_bound hn hb hB (hv y) (hz x rfl))

end LogRank.Torch
