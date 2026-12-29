import SymbolThird

noncomputable section
open Polynomial
namespace PeriodSymbols
variable {K : Type*} [Field K] {A B : K} {m : ℕ}
variable {W : K[X]}

def row (A B : K) (m : ℕ) (W z : K[X]) :=
  ∃ a b c : K, z = C a*U A m + C b*V B + C c*W

def loss (B : K) (W : K[X]) := V B + W

theorem loss_X (hW : Third A B m W) : X*loss B W = U A m - W := by
  unfold loss
  unfold Third at hW
  linear_combination hW

theorem visible (h : Smooth A B) (hm : 3 ≤ m) (hW : Third A B m W) :
    (loss B W).natDegree = m-1 ∧ loss B W ≠ 0 := by
  have hv : (V B).natDegree ≤ 1 := by
    unfold V right
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  have hp : ((X+1)*loss B W).natDegree = m := by
    have hs : (X+1)*loss B W = U A m + V B := by
      rw [add_mul,loss_X hW,one_mul, loss]
      ring
    rw [hs,natDegree_add_eq_left_of_natDegree_lt,degree h (by omega)]
    rw [degree h (by omega)]
    omega
  have hne : loss B W ≠ 0 := by
    intro he
    rw [he,mul_zero,natDegree_zero] at hp
    omega
  have hx : (X+1 : K[X]) ≠ 0 := by
    intro he
    rw [he,zero_mul,natDegree_zero] at hp
    omega
  rw [natDegree_mul hx hne,show (X+1:K[X]).natDegree = 1 by simp] at hp
  exact ⟨by omega, hne⟩

theorem low_linear (a b : K) : (X*C a - C b).natDegree ≤ 1 := by
  apply (natDegree_sub_le _ _).trans
  exact max_le (natDegree_mul_le.trans (by simp)) (by simp)

theorem vanish_both (h : Smooth A B) (hm : 3 ≤ m) (hW : Third A B m W)
    (z : K[X]) : row A B m W z ∧ row A B m W (X*z) ↔ ∃ c : K, z = C c*loss B W := by
  constructor
  · rintro ⟨⟨a,b,c,hz⟩,d,e,f,hx⟩
    have he : (X*C a-C d)*U A m+(X*C b-C e)*V B+(X*C c-C f)*W = 0 := by
      linear_combination hx - X*hz
    obtain ⟨h1,h2⟩ := rel h (by omega) hW ((low_linear b e).trans (by omega))
      ((low_linear c f).trans (by omega)) he
    have h3 := congrArg (eval (-1)) h1
    have hf : f = -c := by
      simp at h3
      exact eq_neg_of_add_eq_zero_left h3.symm
    have hu : (X+1:K[X]) ≠ 0 := by
      intro hu
      have := congrArg (eval 0) hu
      simp at this
    have h4 : X*C a-C d = -C c := by
      apply mul_left_cancel₀ hu
      rw [h1,hf,map_neg]
      ring
    have h5 : X*C b-C e = X*C c := by
      apply mul_left_cancel₀ hu
      rw [h2,hf,map_neg]
      ring
    have ha : a = 0 := by simpa using congrArg (fun p : K[X] => p.coeff 1) h4
    have hb : b = c := by simpa using congrArg (fun p : K[X] => p.coeff 1) h5
    use c
    rw [hz,ha,hb,map_zero,zero_mul,zero_add,loss,mul_add]
  · rintro ⟨c,rfl⟩
    refine ⟨⟨0,c,c,?_⟩,⟨c,0,-c,?_⟩⟩
    · simp [loss,mul_add]
    rw [mul_left_comm,loss_X hW,map_neg,map_zero]
    ring

theorem exact_loss (h : Smooth A B) (hm : 3 ≤ m) (ho : Odd m) :
    ∃ W : K[X], Third A B m W ∧ loss B W ≠ 0 ∧ (loss B W).natDegree = m-1 ∧
      ∀ z, row A B m W z ∧ row A B m W (X*z) ↔ ∃ c : K, z = C c*loss B W := by
  obtain ⟨w,hw⟩ := exists_third A B ho
  exact ⟨w,hw,(visible h hm hw).2,(visible h hm hw).1,vanish_both h hm hw⟩

end PeriodSymbols
end