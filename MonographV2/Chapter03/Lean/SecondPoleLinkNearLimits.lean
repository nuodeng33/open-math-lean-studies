import SecondPoleLinkNearSlope
import SecondPoleLinkNearMixed

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 13000

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem near_weight (t c Z D E C O L P : F) (n : ℕ) (M : Γ)
    (hn : n=2 ∨ n=3) (ht : 1<v t) (hc : v c≤v t) (hm : 0<M)
    (hD : v D<M) (hE : v E≤M) (hC : v C≤M) (hO : v O≤M) (hL : v L≤M) (hP : v P≤M)
    (hs : n=2 → v E<M ∧ v P<M)
    (he : 0=t^n*(Z+D)+c*t*E+c*C+O+t*L+t^2*P) : v Z<M := by
  have hp := zero_lt_one.trans ht
  have hlt : v t<v t^2 := by rw [pow_two];exact lt_mul_of_one_lt_left hp ht
  have hhi : v t^2<v t^3 := by rw [pow_succ (v t) 2];exact lt_mul_of_one_lt_right (pow_pos hp 2) ht
  have high : v t^2≤v t^n := by rcases hn with rfl|rfl;exact le_rfl;exact hhi.le
  have h : t^n*Z= -(t^n*D+c*t*E+c*C+O+t*L+t^2*P) := by linear_combination -he
  have small (x y : F) (hx : v x≤v t) (hy : v y≤M) : v (x*y)<v t^n*M := by
    rw [map_mul]
    exact (mul_le_mul hx hy zero_le zero_le).trans_lt
      (mul_lt_mul_of_pos_right (hlt.trans_le high) hm)
  have quad (x y : F) (hx : v x≤v t^2) (hy : v y≤M)
      (hy' : n=2 → v y<M) : v (x*y)<v t^n*M := by
    rw [map_mul]
    rcases hn with h|h
    · exact (mul_le_mul_of_nonneg_right (hx.trans high) zero_le).trans_lt
        (mul_lt_mul_of_pos_left (hy' h) (pow_pos hp _))
    rw [h]
    exact (mul_le_mul hx hy zero_le zero_le).trans_lt (mul_lt_mul_of_pos_right hhi hm)
  have h1 : v (t^n*D)<v t^n*M := by
    rw [map_mul,map_pow]
    exact mul_lt_mul_of_pos_left hD (pow_pos hp n)
  have hct : v (c*t)≤v t^2 := by
    rw [map_mul,pow_two]
    exact mul_le_mul_of_nonneg_right hc zero_le
  have h4 := hO.trans_lt (lt_mul_of_one_lt_left hm (ht.trans (hlt.trans_le high)))
  have h' : v (t^n*Z)<v t^n*M := by
    rw [h,v.map_neg]
    exact v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt h1
      (quad _ _ hct hE (fun h => (hs h).1))) (small _ _ hc hC)) h4)
      (small _ _ le_rfl hL)) (quad _ _ (map_pow v t 2).le hP (fun h => (hs h).2))
  rw [map_mul,map_pow] at h'
  exact (mul_lt_mul_iff_right₀ (pow_pos hp n)).mp h'

theorem near_weight_scalar (t c Z D E C O L P : DualNumber F) (n : ℕ)
    (ht : t.snd=0) (hc : c.snd=0)
    (he : 0=t^n*(Z+D)+c*t*E+c*C+O+t*L+t^2*P) :
    0=t.fst^n*(Z.snd+D.snd)+c.fst*t.fst*E.snd+c.fst*C.snd+O.snd+t.fst*L.snd+t.fst^2*P.snd := by
  have hp (k : ℕ) : (t^k).snd=0 := by
    induction k with
    | zero => rw [pow_zero];rfl
    | succ k ih =>
      rw [pow_succ]
      change (t^k).fst*t.snd+(t^k).snd*t.fst=0
      rw [ht,ih,mul_zero,zero_mul,zero_add]
  have h := congrArg TrivSqZeroExt.snd he
  simp only [TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_pow,
    show ∀ a b : DualNumber F, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    ht,hc,hp,zero_mul,mul_zero,add_zero] at h
  exact h

#print axioms near_weight
#print axioms near_weight_scalar
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
