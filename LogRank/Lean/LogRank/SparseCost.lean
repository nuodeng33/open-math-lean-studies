module

public import LogRank.ErrorTrim

/-!
The majority entries have weight exactly one. Only the error
entries incur a penalty. The resulting factor scale depends
on the error density.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SparsePhase

open Finset Matrix LogRank.Positive SignTest
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {R d B : ℕ}

def fee (B : ℕ) := 1/(128*(B:ℝ))

def damp (f : X → Y → Bool) (b : Bool) (B : ℕ) (x : X) (y : Y) :=
  1-fee B * error f b x y

theorem cost_piece [Nonempty X] [Nonempty Y] (h : SparseAt f b d)
    (hr : (bitMatrix f).rank ≤ R) (hd : 0 < d) (hB : 64*(R+1) ≤ d*B^2) :
    ∃ (S : Finset X) (T : Finset Y),
      3*(Fintype.card X*Fintype.card Y) ≤ 4*(S.card*T.card) ∧
      Cost (damp (block f S T) b B) 4 := by
  classical
  have hbp : 0 < B := by
    by_contra! hn
    have : B=0 := by omega
    simp [this] at hB
  obtain ⟨S,T,P,he,ht,hs,hT⟩ := trim h hr hd
  let u := Real.sqrt (8*Fintype.card X / (d:ℝ))
  have hu : 0 < u := by unfold u; positivity
  have hu' : u^2 = (8:ℝ)*Fintype.card X / d := Real.sq_sqrt (by positivity)
  let a := fun i : ↥S => fun j => u * P i.val j / (B:ℝ)
  let c := fun y : ↥T => fun j => error f b j y.val / u
  have ha (x) : Ball (a x) := by
    unfold Ball a
    simp only [inv_pow,mul_pow,div_eq_mul_inv,← sum_mul,← mul_sum]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul,hu',div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    have hh : (64:ℝ)*(R+1) ≤ d*(B:ℝ)^2 := by exact_mod_cast hB
    linarith [hs x x.property]
  have hc (y) : Ball (c y) := by
    unfold Ball c
    simp only [mul_pow,inv_pow,div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul,hu',le_div_iff₀ (by positivity),
      mul_comm]
    exact hT y y.property
  have hf : Feasible (gramPair a c) := ⟨X,inferInstance,a,c,ha,hc,rfl⟩
  refine ⟨S,T,ht,?_⟩
  convert negative_cost hf using 1
  funext x y
  have hv : (B:ℝ)*gramPair a c x y = error f b x.val y.val := by
    rw [← show (P*error f b) x.val y.val = error f b x.val y.val by rw [he],
      Matrix.mul_apply,gramPair,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold a c
    field_simp
  change 1-fee B*error f b x.val y.val = _
  rw [← hv,fee]
  field_simp

end LogRank.SparsePhase
