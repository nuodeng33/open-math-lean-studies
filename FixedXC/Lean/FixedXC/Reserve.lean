module

public import FixedXC.Masks

/-! Accounting for the share of each coordinate already used by the other bands. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

variable {r n t k : ℕ} {K : ℝ} (B : Bands n t k) (A : Fin n → Row r)

def charge (K : ℝ) (b : Fin t) (p q : Fin r) (c : Row r) (onB : Fin t → Bool)
    (i : Fin t) (j : Fin r) : ℝ :=
  if onB i ∧ j = (if i < b then p else q) then reserve K r * |c j| else 0

def sent (B : Bands n t k) (A : Fin n → Row r) (K : ℝ) (b : Fin t) (p q : Fin r)
    (c : Row r) (onB : Fin t → Bool) (x : Grid t k) : ℝ :=
  if onB x.1 then packet B A K b p q c x else 0

theorem charge_bound (hK : 0 < K) (b i : Fin t) (p q : Fin r) (c : Row r)
    (onB : Fin t → Bool) (j : Fin r) :
    charge K b p q c onB i j ≤ reserve K r * |c j| := by
  unfold charge
  by_cases e : onB i ∧ j = (if i < b then p else q)
  · rw [ite_eq_left e]
  · rw [ite_eq_right e]
    unfold reserve
    positivity

theorem charge_eq (b : Fin t) (p q : Fin r) (c : Row r)
    (onB : Fin t → Bool) (x : Grid t k) (hx : x.1 ≠ b) :
    sent B A K b p q c onB x = eval (B.rows A x) (charge K b p q c onB x.1) := by
  rcases lt_or_gt_of_ne hx with h|h
  · cases hc : onB x.1 <;> simp [sent,packet,charge,eval,h,hc,mul_comm]
  · cases hc : onB x.1 <;> simp [sent,packet,charge,eval,h,hc,not_lt.mpr h.le,mul_comm]

def spent (K : ℝ) (S : Finset (Fin t)) (p q : Fin t → Fin r)
    (c : Row r) (m : Fin t → Fin t → Bool) (i : Fin t) (j : Fin r) :=
  ∑ b ∈ S, charge K b (p b) (q b) c (m b) i j

variable {S : Finset (Fin t)} {p q : Fin t → Fin r} {c : Row r}
  {m : Fin t → Fin t → Bool}

lemma spent_eq (x : Grid t k) (hx : x.1 ∉ S) :
    (∑ b ∈ S, sent B A K b (p b) (q b) c (m b) x) =
      eval (B.rows A x) (spent K S p q c m x.1) := by
  unfold eval spent
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := S)]
  refine Finset.sum_congr rfl fun b hb => ?_
  exact charge_eq B A b (p b) (q b) c (m b) x (by rintro he; exact hx (he.symm ▸ hb))

lemma spent_le (hK : 0 < K) (h2 : 2 * (r:ℝ) * r ≤ K) (hs : S.card ≤ r)
    (i : Fin t) (j : Fin r) : spent K S p q c m i j ≤ |c j|/2 := by
  calc
    _ ≤ ∑ _b ∈ S, reserve K r * |c j| :=
      Finset.sum_le_sum fun b _ => charge_bound hK b i _ _ c _ _
    _ = S.card * (reserve K r * |c j|) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (r:ℝ) * (reserve K r * |c j|) := by
      have hh : (S.card : ℝ) ≤ r := by exact_mod_cast hs
      exact mul_le_mul_of_nonneg_right hh (by unfold reserve; positivity)
    _ ≤ |c j| / 2 := by
      unfold reserve
      field_simp
      linarith only [mul_le_mul_of_nonneg_right h2 (abs_nonneg (c j))]

lemma sent_exact (h₁ : ∀ b ∈ S, m b b = true)
    (h₂ : ∀ b ∈ S, ∀ j ∈ S, j ≠ b → m b j = false) (x : Grid t k) (hx : x.1 ∈ S) :
    (∑ b ∈ S, sent B A K b (p b) (q b) c (m b) x) = eval (B.rows A x) c := by
  rw [Finset.sum_eq_single_of_mem _ hx]
  · simp only [sent,h₁ _ hx,ite_true,packet,lt_self_iff_false,ite_false]
  · intro b hb he
    simp [sent,h₂ b hb _ hx (Ne.symm he)]

end FixedXC
