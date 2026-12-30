module

public import LogRank.JointSelectEnergy
public import LogRank.JointSelect

/-! A single target bit costs a factor 3/4. Exceptional letters pay for a wrong bit through their greater relative densities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
variable {s g ℓ : ℕ} {t ε : ℝ}

theorem score_step {f : X → Y → Bool} (z : W Bool (s+1)) (i : X) (j : Y)
    (x : W X s) (y : W Y s) :
    score z (RelayGrid.addr f (Fin.cons i x) (Fin.cons j y)) =
      (if f i j = z 0 then (1:ℝ) else 1/4) *
        score (fun k => z k.succ) (RelayGrid.addr f x y) := by
  simp only [score,RelayGrid.addr,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rfl

theorem toll (hm : 64 ≤ m) : (11/10*(3/4):ℝ)^m ≤ 1/4096 :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans (by norm_num)

theorem step_bound {p q u v D α β : ℝ}
    (hm : 64 ≤ m) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : v ≤ 11/10*D) (hc : 1/4096 ≤ α*β*t^m)
    (h : (u*t*(3/4)^s)^m * ((α*p)*(β*q)) ≤ v^m) :
    (u*(3/4)^(s+1))^m * (p*q) ≤ D^m := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < (11/10)^m)
  calc
    _ = (u*(3/4)^s)^m * (p*q) * (11/10*(3/4))^m := by
      rw [pow_succ]
      simp only [mul_pow]
      ring
    _ ≤ (u*(3/4)^s)^m * (p*q) * (α*β*t^m) :=
      mul_le_mul_of_nonneg_left ((toll hm).trans hc) (by positivity)
    _ = (u*t*(3/4)^s)^m * ((α*p)*(β*q)) := by simp only [mul_pow]; ring
    _ ≤ v^m := h
    _ ≤ _ := (pow_le_pow_left₀ hv ha m).trans_eq (mul_pow _ _ _)

end LogRank.JointSelect
