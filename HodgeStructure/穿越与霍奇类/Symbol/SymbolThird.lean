import SymbolBase

noncomputable section
open Polynomial
namespace PeriodSymbols
variable {K : Type*} [Field K] {A B : K} {m : ℕ}

def Third (A B : K) (m : ℕ) (W : K[X]) : Prop :=
  (X+1)*W = U A m - X * V B

theorem exists_third (A B : K) (h : Odd m) : ∃ W, Third A B m W := by
  have he : Even (m-1) := by
    obtain ⟨n, hn⟩ := h
    exact ⟨n,by omega⟩
  have hd : X - C (-1:K) ∣ U A m - X * V B := by
    rw [dvd_iff_isRoot]
    unfold IsRoot
    simp [U,V,left,right,he.neg_one_pow]
  obtain ⟨W, hW⟩ := hd
  exact ⟨W,by simpa [Third] using hW.symm⟩

variable {W : K[X]}

theorem unique_third (h : Third A B m W) {W' : K[X]} (h' : Third A B m W') :
    W = W' := by
  have hx : (X+1 : K[X]) ≠ 0 := by
    intro he
    have ht := congrArg (eval 0) he
    simp at ht
  exact mul_left_cancel₀ hx (h.trans h'.symm)

theorem rel (h : Smooth A B) (hm : 2 ≤ m) (hW : Third A B m W)
    {p q z : K[X]} (hq : q.natDegree ≤ m-2) (hz : z.natDegree ≤ m-2)
    (hr : p * U A m + q * V B + z * W = 0) :
    (X+1)*p = -z ∧ (X+1)*q = X*z := by
  have hn : ((X+1)*q-X*z).natDegree < m := by
    have ha := natDegree_sub_le ((X+1)*q) (X*z)
    have hb : ((X+1)*q).natDegree ≤ 1+q.natDegree := by
      apply natDegree_mul_le.trans
      have hv : (X+1 : K[X]).natDegree = 1 := by simp
      rw [hv]
    have hc : (X*z).natDegree ≤ 1+z.natDegree := by
      exact natDegree_mul_le.trans (by rw [natDegree_X])
    omega
  have ht : ((X+1)*p+z)*U A m + ((X+1)*q-X*z)*V B = 0 := by
    unfold Third at hW
    linear_combination (X+1)*hr - z*hW
  obtain ⟨hr₁,hr₂⟩ := syzygy h (by omega) hn ht
  exact ⟨eq_neg_of_add_eq_zero_left hr₁,sub_eq_zero.mp hr₂⟩

theorem independent (h : Smooth A B) (hm : 2 ≤ m) (hW : Third A B m W)
    {p q : K[X]} {c : K} {j : ℕ} (hj : j ≤ m-2) (hq : q.natDegree ≤ j)
    (hr : p * U A m + q * V B + C c * X^j * W = 0) :
    p = 0 ∧ q = 0 ∧ c = 0 := by
  have hq' := hq.trans hj
  have hz : (C c*X^j).natDegree ≤ m-2 := by
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact hj)
  have ht := congrArg (eval (-1)) (rel h hm hW hq' hz hr).1
  have hc : c = 0 := by
    have hc' : c * (-1:K)^j = 0 := by simpa [eq_comm] using ht
    exact (mul_eq_zero.mp hc').resolve_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [hc,map_zero,zero_mul,zero_mul,add_zero] at hr
  exact ⟨(syzygy h (by omega) (by omega) hr).1,
         (syzygy h (by omega) (by omega) hr).2,hc⟩

end PeriodSymbols
end