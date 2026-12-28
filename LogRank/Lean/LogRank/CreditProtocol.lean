module

public import LogRank.CreditAlphabet

/-! From a family of row tests to the binary protocol of the
log-rank problem. Only one fixed separating list is required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {f : X → Y → Bool} {n d k h : ℕ}

def questions (f : X → Y → Bool) (l : I → Y) (i : I) (x : Set.range f) : ℝ :=
  if x.val (l i) then -1 else 1

omit [Fintype X] [Fintype Y] [Fintype I] in
theorem yes_no (f : X → Y → Bool) (l : I → Y) : decides (questions f l) := by
  intro i x
  unfold questions
  split <;> norm_num

omit [Fintype X] in
theorem questions_exist (f : X → Y → Bool) :
    ∃ l : Fin (bitMatrix f).rank → Y, distinguishes (questions f l) := by
  obtain ⟨l,hl⟩ := row_separator f
  refine ⟨l,?_⟩
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ he
  apply Subtype.ext
  exact (hl x y).mpr fun i => by
    have h := he i
    change (if f x (l i) then (-1:ℝ) else 1) =
      (if f y (l i) then (-1:ℝ) else 1) at h
    cases hx : f x (l i) <;> cases hy : f y (l i) <;> first | rfl | norm_num [hx,hy] at h

def safe (s c : I → X → ℝ) (n : ℕ) :=
  unpaid (fair X) c n ≤ 1/2 ∨
    ∃ b : I → ℝ, (∀ i, (b i)^2 = 1) ∧ sideLoss (fair X) s c b n ≤ 1/2

theorem messages {l : I → Y} {z : Set.range f → Z → ℝ}
    {c : I → Set.range f → ℝ}
    (hl : distinguishes (questions f l)) (ht : 0 ≤ t) (hd : affordable z (n*t) d)
    (hc : ∀ i x, Separates (kernel t z) x (questions f l i) (c i x))
    (he : safe (questions f l) c n)
    (hk : 8 * (Fintype.card Z+1)^d ≤ 2^k) : Computes f (k+1) := by
  apply computes_row_count
  cases isEmpty_or_nonempty (Set.range f) with
  | inl h => simp
  | inr h => exact (count ht hd (yes_no _ _) hl hc he).trans hk

theorem fit_messages {l : I → Y} {z : Set.range f → Z → ℝ}
    {v : I → J → ℝ} {F : Matrix (Set.range f) J ℝ}
    {A : Set.range f → Matrix (Set.range f) J ℝ} {c : I → Set.range f → ℝ}
    (hl : distinguishes (questions f l))
    (ht : 0 ≤ t) (hd : affordable z (n*t) d) (h : Fit z t F A)
    (hv : ∀ i, F *ᵥ v i = questions f l i)
    (hc : ∀ i x, 0 ≤ c i x)
    (hm : ∀ i x, c i x * (v i ⬝ᵥ bill z t A x *ᵥ v i - 1) ≤ 1)
    (he : safe (questions f l) c n)
    (hk : 8 * (Fintype.card Z+1)^d ≤ 2^k) : Computes f (k+1) := by
  apply messages hl ht hd _ he hk
  intro i x
  apply credit.separates _ (yes_no f l i)
  rw [← hv,(h.credit_spec ht x _ (hc i x)),hv,yes_no f l i x]
  exact hm i x

theorem uniform_safe (s : I → X → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hn : 2*Fintype.card I ≤ (1+4*c)^n) : safe s (fun _ _ => c) n := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    left
    norm_num [unpaid]
  | inr h =>
    left
    have hh : 0 < (1+4*c)^n := by positivity
    rw [unpaid]
    simp only [← sum_div,(fair_law X).2,sum_const,card_univ,nsmul_eq_mul,
      mul_one]
    rw [div_le_iff₀ hh]
    linarith only [hn]

theorem common_price (f : X → Y → Bool) :
    ∃ l : Fin (bitMatrix f).rank → Y, distinguishes (questions f l) ∧
    ∀ {z : Set.range f → Z → ℝ} {n d k : ℕ} {t c : ℝ}, 0 ≤ t → affordable z (n*t) d →
    (∀ i x, Separates (kernel t z) x (questions f l i) c) →
    0 ≤ c → 2*(bitMatrix f).rank ≤ (1+4*c)^n →
    8 * (Fintype.card Z+1)^d ≤ 2^k → Computes f (k+1) := by
  obtain ⟨l,hl⟩ := questions_exist f
  refine ⟨l,hl,?_⟩
  intro z n d k t c ht hd hq hc hn hk
  apply messages hl ht hd hq _ hk
  apply uniform_safe _ _ hc
  rwa [Fintype.card_fin]

end LogRank.Angle
