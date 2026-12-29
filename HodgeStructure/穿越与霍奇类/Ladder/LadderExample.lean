import LadderTable

noncomputable section
namespace SlopeOrders
variable {r m c μ N k f e : ℚ}
variable {t : ℚ} {E : Type*} [AddCommGroup E] [Module ℚ E]
open Finset

theorem sample :
    s 1 (-2) = -5 ∧
    a 266 532 1 (-2) 0 = 266 ∧ a 266 532 1 (-2) 1 = -1 ∧
    a 266 532 1 (-2) 2 = 3/2120 ∧ y 532 1 (-2) 0 = 532 ∧
    y 532 1 (-2) 1 = -1 ∧ u 266 532 1 (-2) 0 = -273714 ∧
    u 266 532 1 (-2) 1 = 513 := by
  norm_num [s,a,u,b,y,base,d,weight]

theorem sampleNever {j : ℕ} (hj : j ≤ 256) :
    y 532 1 (-2) j ≠ 0 ∧ a 266 532 1 (-2) j ≠ 0 ∧
    u 266 532 1 (-2) j ≠ 0 := by
  have h := baseNonzero (k:=1) (t:= -2) (by norm_num) (by norm_num) hj
  have hj' : (j:ℚ) ≤ 256 := by exact_mod_cast hj
  have hp : (0:ℚ) ≤ (j:ℚ) := by positivity
  have hu : u 266 532 1 (-2) j = 266*(3*j-1029)*base 1 (-2) j := by
    unfold u s a b y weight
    ring
  rw [hu]
  exact ⟨mul_ne_zero (by norm_num) h,mul_ne_zero (by linarith : (266:ℚ) - j*532/(-2) ≠ 0) h,
    mul_ne_zero (by linarith) h⟩

theorem exactSample (L : E →ₗ[ℚ] E) (X P W V : ℕ → E) (g : ℚ)
    (h : good 1 (-2) L X P 0)
    (h' : good 1 (-2) L W V (fun i => (g*1*weight i) • X i)) :
    L (total 257 (a 266 532 1 (-2)) X) = total 257 (y 532 1 (-2)) P ∧
    L (total 257 (y 532 1 (-2)) W) = g • (total 257 (u 266 532 1 (-2)) X +
      (5:ℚ) • total 257 (a 266 532 1 (-2)) X) ∧
    L (total 257 (u 266 532 1 (-2)) X) = (3:ℚ) • total 257 (y 532 1 (-2)) P := by
  have ht := allSlots (r:=266) (m:=532) L X P W V g h h' (by norm_num) (by norm_num)
  rw [sample.1,neg_smul,sub_neg_eq_add,show -(2+(-5:ℚ)) = 3 by norm_num] at ht
  exact ht

end SlopeOrders
