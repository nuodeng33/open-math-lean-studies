module

public import LogRank.KeepRank

/-! Sparse deletion controls the trace norm after the sign channel.
No spectral threshold or common eigenbasis is used. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


variable {q : Y → ℝ} {A : Matrix X X ℝ}

def diagSum (A : Matrix X X ℝ) := ∑ x, |A x x|

open scoped Classical in
def discarded (E : X → Y → Prop) (q : Y → ℝ) (A : Matrix X X ℝ) :=
  ∑ x, ∑ y, if E x y then |A x x| * (q y)^2 else 0

theorem twist_tally (E : X → Y → Prop) (f : X → Y → Bool) (A : Matrix X X ℝ)
    (hq : ∑ y, q y ^ 2 = 1) :
    leftOver (keep f q A) E (fun _ => q) + discarded E q A = diagSum A := by
  classical
  rw [leftOver,discarded,diagSum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  calc
    _ = ∑ y, |A x x| *(q y)^2 := by
      apply sum_congr rfl
      intro y _
      split
      · rw [zero_add]
      rw [add_zero,show keep f q A x (x,y) = q y * A x x by simp [keep],
        mul_comm (q y),mul_assoc,← sq,abs_mul,abs_of_nonneg (sq_nonneg (q y))]
    _ = _ := by rw [← Finset.mul_sum,hq,mul_one]

theorem twist_obstruction (hu : 0 < u) (hf : ¬Rich u f)
    (hq : ∑ y, q y ^ 2 = 1)
    (hr : ((bitMatrix f).rank + 1)*A.rank ≤ 2^u) :
    ∃ E, Thin u E ∧ (u:ℝ) * (diagSum A - discarded E q A) ≤ nuclear (twist f q A) := by
  obtain ⟨E,he,h⟩ := charge_outside hu hf keep_compliant ((keep_rank f q A).trans hr)
  refine ⟨E,he,?_⟩
  rw [← twist_tally E f A hq,add_sub_cancel_right]
  exact (h _ (fun _ => hq.le)).trans (nuclear_keep A f hq)

open scoped Classical in
theorem thin_count (E : X → Y → Prop) :
    (∑ x, ∑ y, if E x y then (1:ℝ) else 0) = population E := by
  rw [sum_comm,population,Nat.cast_sum]
  apply sum_congr rfl
  intro y _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem discarded_max (E : X → Y → Prop)
    (hc : ∀ x y, |A x x| * (q y)^2 ≤ a) :
    discarded E q A ≤ population E * a := by
  classical
  rw [discarded,← thin_count,Finset.sum_mul]
  apply sum_le_sum
  intro x _
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro y _
  split
  · rw [one_mul]; exact hc _ _
  rw [zero_mul]

theorem discarded_sq (E : X → Y → Prop) (A : Matrix X X ℝ) (q : Y → ℝ) :
    (discarded E q A)^2 ≤
      population E * ((∑ x, (A x x)^2) * ∑ y, (q y)^4) := by
  classical
  let F (i : X × Y) : ℝ := if E i.1 i.2 then 1 else 0
  let G (i : X × Y) := |A i.1 i.1| * (q i.2)^2
  have h := sum_mul_sq_le_sq_mul_sq univ F G
  have hf : ∑ i, F i ^ 2 = (population E:ℝ) := by
    rw [Fintype.sum_prod_type,← thin_count]
    simp [F,ite_pow]
  have hg : ∑ i, G i ^ 2 = (∑ x, (A x x)^2) * ∑ y, (q y)^4 := by
    rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
    simp only [G,mul_pow,sq_abs,← pow_mul]
  rw [hf,hg,Fintype.sum_prod_type] at h
  simpa only [F,G,ite_mul,zero_mul,one_mul,discarded] using h

theorem Thin.real {E : X → Y → Prop} (he : Thin u E) :
    (2:ℝ)^u * (population E:ℝ) < Fintype.card X * (Fintype.card Y:ℝ) := by
  unfold Thin at he
  exact_mod_cast he

theorem diagSum_nn (A : Matrix X X ℝ) : 0 ≤ diagSum A := sum_nonneg fun _ _ => abs_nonneg _

def Diffuse (u : ℕ) (q : Y → ℝ) (A : Matrix X X ℝ) :=
  ∃ a : ℝ, 0 ≤ a ∧ (∀ x y, |A x x| * (q y)^2 ≤ a) ∧
    2*(Fintype.card X * (Fintype.card Y:ℝ))*a ≤ 2^u * diagSum A

theorem Diffuse.lost {E : X → Y → Prop} (h : Diffuse u q A) (he : Thin u E) :
    2 * discarded E q A ≤ diagSum A := by
  obtain ⟨a,ha,hb,hc⟩ := h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^u)
  calc
    _ ≤ 2^u * (2 * (population E * a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (discarded_max E hb) (by norm_num))
        (by positivity)
    _ = 2 * (2^u * (population E:ℝ)) * a := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he.real.le (by norm_num)) ha).trans hc

end LogRank.Angle
