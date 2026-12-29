module

public import LogRank.BlockLimitFrame

/-! Equality is easy for protocols but requires a large quadratic price even at a single row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLimit

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm BlockMoment
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] {a : Fin n → I → ℝ}
  {R : Matrix I I ℝ} {D : I → Matrix I I ℝ}

variable {B : Fin n → I → ℝ}

theorem high (ha : Labels (equal n) a B h) {x : Fin n} (hx : Solves a x k) :
    n ≤ 68*k+1 := by
  have hn : 0 < n := Fin.pos x
  obtain ⟨R,D,he,hp⟩ := hx
  have ht := sum_le_sum (s := univ) fun w : Fin n × Fin n =>
    fun _ => short hp (Nat.cast_nonneg _) he (dist ha hn w.1 x) (dist ha hn w.2 x)
  rw [energy ha hn,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at ht
  have hh := ((frame ha hn).fee R).trans
    (mul_le_mul_of_nonneg_left hp.1 (by norm_num))
  have hs : (n:ℝ)*n*(8*k*(8/(n:ℝ))^2) = 512*k := by
    field_simp
    ring
  rw [hs] at ht
  have hv : (n:ℝ) ≤ 68*k+1 := by linarith only [ht,hh]
  exact_mod_cast hv

omit [Fintype I] in
theorem excluded (hn : 68*k+1 < n) : ¬ Available (equal n) h k q := by
  rintro ⟨_,_,_,_,H,he⟩
  rw [Fintype.card_fin] at he
  have hp : 0 < n := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hp.trans_le he))
  exact hn.not_ge (high H (mem_filter.mp hx).2)

omit [Fintype I] in
theorem separation (hn : 68*k+1 < n) :
    (commMatrix (equal n)).rank = n ∧ detCommComplexity (equal n) ≤ height n+1 ∧
    ¬ Available (equal n) h k q ∧ ¬ Available (Function.swap (equal n)) h k q := by
  have hs : Function.swap (equal n) = equal n := by
    funext i j
    simp [Function.swap,equal,eq_comm]
  rw [hs]
  refine ⟨?_,(computes_direct ?_ _).cost_le,excluded hn,excluded hn⟩
  · have he : commMatrix (equal n) = 1 := by
      ext i j
      simp [commMatrix,equal,Matrix.one_apply]
    rw [he,rank_one,Fintype.card_fin]
  rw [Fintype.card_fin]
  exact (lt_two_height n).le

end LogRank.BlockLimit
