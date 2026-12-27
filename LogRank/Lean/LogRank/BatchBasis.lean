module

public import LogRank.RidgeBatch
public import LogRank.BasisApprox
public import LogRank.EnergyBasis

/-!
Sharp quantifier order for a batch. The basis of actual columns and the
polynomial dictionaries are fixed before sampling. They may use different
polynomials for each position. Shared real parameters may be picked after
all rows in the sample are known.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank
open Matrix Finset MvPolynomial
variable {X Y : Type} {f : X → Y → Bool} {r q h n d p : ℕ}

/-- Values on a spanning list of actual columns. -/
def rowCode (f : X → Y → Bool) (c : Fin r → Y) (x : X) : Fin r → ℝ :=
  fun j => bitMatrix f x (c j)

theorem rowCode_energy (f : X → Y → Bool) (c : Fin r → Y) (x : X) :
    rowCode f c x ⬝ᵥ rowCode f c x ≤ (r:ℝ)+1 := by
  unfold dotProduct
  apply (sum_le_card_nsmul univ _ 1 ?_).trans
  · rw [nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin]
    exact le_add_of_nonneg_right zero_le_one
  intro j _
  have hh : rowCode f c x j = 0 ∨ rowCode f c x j = 1 := RealMenu.binary f x (c j)
  rcases hh with h|h <;> simp [h]

theorem thin_near [Fintype X] [Fintype Y] (c : Fin r → Y)
    (hc : Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) =
      Submodule.span ℝ (Set.range (bitMatrix f).col))
    (A : Matrix (Fin r) (Fin q) ℝ) (hq : q ≤ (r+1)/2) :
    Thin f (shrink r) (Ridge.near (rowCode f c) A (cubicRadius r)) := by
  let V := Ridge.near (rowCode f c) A (cubicRadius r)
  let g (x : ↥V) (j : Fin r) := f x.val (c j)
  choose a ha using fun x : ↥V => Ridge.mem_near.mp x.property
  let L := Matrix.of a
  have hr : (L * Aᵀ).rank ≤ (r+1)/2 :=
    (rank_mul_le_left _ _).trans (L.rank_le_card_width.trans
      ((Fintype.card_fin q).trans_le hq))
  change ((bitMatrix f).submatrix (Subtype.val : ↥V → X) id).rank ≤ _
  rw [Energy.basis_rank _ _ hc]
  apply rank_round_table (f := g) _ hr
  intro x j
  have he : (L * Aᵀ) x j = (A *ᵥ a x) j := by
    rw [Matrix.mul_apply,mulVec,dotProduct_comm]
    rfl
  rw [he]
  exact ha x j

def batchPower (r h : ℕ) : ℕ :=
  (2*h+2)*(r+1)*(4*(r+1)+1)^6

theorem batch_precision (r h : ℕ) :
    ((2*h+2:ℕ):ℝ)*((r:ℝ)+1) ≤ (batchPower r h:ℝ)*cubicRadius r^2 := by
  unfold batchPower cubicRadius
  push_cast
  have hp : 0 < 4*((r:ℝ)+1)+1 := by positivity
  apply le_of_eq
  rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one]
  exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')).symm

/-- Combined cost of score degree and sample size. -/
def batchBase (r h n d : ℕ) : ℕ := n*(batchPower r h*(r*(2*d)))+1

theorem batch_factor (h : ℕ) : 4*2^h*2^h = 2^(2*h+2) := by
  rw [two_mul,pow_add,pow_add]
  ring

/-- An exact low-rank strip follows from success with probability
at least 2^(-hn). Parameters may be chosen separately for every tuple.
The successful set may be arbitrary. -/
theorem polynomial_strip [Fintype X] [Nonempty X] [Fintype Y]
    {ι : Type} [Fintype ι]
    (c : Fin r → Y) (hc : Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) =
      Submodule.span ℝ (Set.range (bitMatrix f).col))
    (B : Fin n → Matrix (Fin r) (Fin q) (MvPolynomial ι ℝ))
    (hd : ∀ i j l, (B i j l).totalDegree ≤ d) (hn : 0 < n) (hq : q ≤ (r+1)/2)
    (hcost : batchBase r h n d ^ Fintype.card ι ≤ (2^h)^n)
    (S : Finset (Fin n → X)) (hs : Fintype.card X ^ n ≤ (2^h)^n*S.card)
    (hf : ∀ v ∈ S, Ridge.Match (fun _ => rowCode f c) B v) :
    ∃ U : Finset X, Fintype.card X ≤ 2^(2*h+2)*U.card ∧ Thin f (shrink r) U := by
  obtain ⟨i,x,hx⟩ := Ridge.batch_descent (fun _ => rowCode f c) B hd
    (show (1:ℝ) ≤ r+1 by simp) (fun _ => rowCode_energy f c)
    hn (Nat.two_pow_pos h) (Nat.two_pow_pos h) (m := batchPower r h)
    (by rw [Fintype.card_fin]; exact hcost) (cubicRadius_pos r)
    (batch_precision r h) (batch_factor h).le S hs hf
  rw [batch_factor] at hx
  exact ⟨_,hx,thin_near c hc (Ridge.dictionary (B i) x) hq⟩

/-- Each accepted tuple needs one shared parameter setting.
The tuples are ordered and allow repetition. -/
def BatchFit [Fintype X] (f : X → Y → Bool) (r h : ℕ) : Prop :=
  ∃ (c : Fin r → Y) (n q d p : ℕ)
    (B : Fin n → Matrix (Fin r) (Fin q) (MvPolynomial (Fin p) ℝ))
    (S : Finset (Fin n → X)),
    Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) =
      Submodule.span ℝ (Set.range (bitMatrix f).col) ∧
    (∀ i j l, (B i j l).totalDegree ≤ d) ∧ 0 < n ∧ q ≤ (r+1)/2 ∧
    batchBase r h n d ^ p ≤ (2^h)^n ∧ Fintype.card X ^ n ≤ (2^h)^n*S.card ∧
    ∀ v ∈ S, Ridge.Match (fun _ => rowCode f c) B v

theorem BatchFit.strip [Fintype X] [Fintype Y] [Nonempty X] (hf : BatchFit f r h) :
    ∃ U : Finset X, Fintype.card X ≤ 2^(2*h+2)*U.card ∧ Thin f (shrink r) U := by
  obtain ⟨c,n,q,d,p,B,S,hc,hd,hn,hq,hw,hs,hf⟩ := hf
  exact polynomial_strip c hc B hd hn hq (by rw [Fintype.card_fin]; exact hw) S hs hf

end LogRank
