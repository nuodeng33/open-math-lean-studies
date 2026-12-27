module

public import LogRank.ParallelEvents

/-! With t independent coordinates the logarithm of the sample size
can be multiplied by t. Reserve one extra bit per coordinate for
the common diagonal class. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {t s N : ℕ}

open Signal

theorem single_price (hn : 0 < n) (hm : 2 ≤ m) :
    ((2:ℝ)^(n+1))^m * (4*((scale n)⁻¹ ^ m)) < 1 := by
  let u := (2:ℝ)^(2*n)
  have hx : (2:ℝ)^(n+1) ≤ u :=
    pow_le_pow_right₀ (by norm_num) (show n+1 ≤ 2*n by omega)
  have hu : 4 < u^m := by
    unfold u
    rw [← pow_mul]
    have hp : 2 < 2*n*m :=
      lt_of_lt_of_le (by decide : 2 < 2*1*2) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hm)
    rw [show (4:ℝ) = 2^2 by norm_num]
    exact pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) hp
  have hs : scale n = u^2 := by rw [scale]; unfold u; rw [← pow_mul]; ring_nf
  rw [hs,inv_pow,← pow_mul u,Nat.mul_comm 2 m,pow_mul _ m 2,← mul_assoc,← div_eq_mul_inv]
  rw [div_lt_one (by positivity)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx m)
    (by norm_num : (0:ℝ) ≤ 4)).trans_lt
  rw [sq]
  exact mul_lt_mul_of_pos_left hu (by linarith)

def length (t n : ℕ) := 2^(t*(n+1))

theorem many_price (ht : 0 < t) (hn : 0 < n) (hm : 2 ≤ m) :
    (Fintype.card (Fin m ↪ Fin (length t n)):ℝ) * (4*((scale n)⁻¹ ^ m))^t < 1 := by
  have hr : (Fintype.card (Fin m ↪ Fin (length t n)):ℝ) ≤ (length t n:ℝ)^m := by
    have he := Fintype.card_le_of_injective
      (fun a : Fin m ↪ Fin (length t n) => (a : Fin m → Fin (length t n)))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    simp only [Fintype.card_fun,Fintype.card_fin] at he
    exact_mod_cast he
  have hz : 0 < scale n := scale_pos _
  apply (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt
  rw [length,Nat.cast_pow,Nat.cast_ofNat,Nat.mul_comm t,pow_mul,
    ← pow_mul,Nat.mul_comm t m,pow_mul,← mul_pow]
  exact pow_lt_one₀ (by positivity) (single_price hn hm) ht.ne'

omit [Nonempty X] in
theorem select_point {I : Type} [Fintype I] (g : X → I → ℝ) (hp : ∀ x i, 0 ≤ g x i)
    {p : ℝ} (hm : ∀ i, avg (fun x => g x i) ≤ p) (ht : (Fintype.card I:ℝ)*p < 1)
    (hx : Nonempty X) : ∃ x, ∀ i, g x i < 1 := by
  let _ := hx
  obtain ⟨x,_,he⟩ := select_lists (fun x (_ : Unit) i => g x i) (fun x _ => hp x)
    (fun i => by simpa only [avg_const] using hm i) ht
  exact ⟨x,he⟩

theorem DenseErrors.sample_many (h : ∀ b, DenseErrors f b D n) (hd : 0 < D) (hn : 0 < n)
    (ht : 0 < t) :
    ∃ z : Fin t → Lists X Y (length t n), ∀ a : Fin (side D n) ↪ Fin (length t n),
      ¬ ∀ i : Fin t, ∃ b : Bool, ∀ j k, f ((z i).1 (a j)) ((z i).2 (a k)) = b := by
  have hm : 2 ≤ side D n :=
    (by decide : 2 ≤ 16*1*1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hn)
  obtain ⟨z,hz⟩ := select_point
    (fun z : Fin t → Lists X Y (length t n) => fun a : Fin (side D n) ↪ Fin (length t n) =>
      ∏ i, hit f a (z i)) (fun _ _ => prod_nonneg (fun _ _ => hit_nn _ _ _))
    (fun a => DenseErrors.parallel h hn hd a t) (many_price ht hn hm) inferInstance
  refine ⟨z,fun a ha => (hz a).not_ge ?_⟩
  rw [← prod_const_one (s := (univ : Finset (Fin t)))]
  refine prod_le_prod₀ (fun _ _ => zero_le_one) ?_
  intro i _
  obtain ⟨b,hb⟩ := ha i
  exact hit_one hb

end LogRank.Grid
