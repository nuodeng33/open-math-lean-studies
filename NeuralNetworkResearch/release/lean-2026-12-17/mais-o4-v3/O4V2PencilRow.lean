import O4V2Pencil
import MAISO4Three

/-! Re-evaluate the actual row integrals. No formal replacement of L by a
surrogate: the recurrence includes the atomic part of every input coordinate. -/
open Set MeasureTheory
namespace MAIS.O4.V2.Pencil
noncomputable section
open SparseUniform O4FirstCap Rank

private theorem one {p : ℕ} (hp : 0 < p) {g : ℝ} (hg : g ≠ 0) (d : ℝ) :
    moment (3/4) p (fun _ : Fin 1 => g) d =
      3/4 * relu d ^ p + (1/4) * ((relu (g+d)^(p+1) - relu d^(p+1))/(((p:ℝ)+1)*g)) := by
  have hs : 0 ≤ (3:ℝ)/4 := by norm_num
  have ht : (3:ℝ)/4 ≤ 1 := by norm_num
  rw [moment_step hs ht hp _ _ 0]
  simp only [hg,if_false,moment_zero hs ht]
  ring

private theorem two {p : ℕ} (hp : 0 < p) {g : ℝ} (hg : g ≠ 0) (d : ℝ) :
    moment (3/4) p (fun _ : Fin 2 => g) d =
      9/16*relu d^p + 3/8*(relu (g+d)^(p+1)-relu d^(p+1))/(((p:ℝ)+1)*g)
      + 1/16*(relu (g+(g+d))^(p+2)-2*relu (g+d)^(p+2)+relu d^(p+2))/
        (((p:ℝ)+1)*((p:ℝ)+2)*g^2) := by
  have hs : 0 ≤ (3:ℝ)/4 := by norm_num
  have ht : (3:ℝ)/4 ≤ 1 := by norm_num
  rw [moment_step hs ht hp _ _ 0]
  simp only [hg,if_false,Function.comp_def,one hp hg,one (show 0 < p+1 by omega) hg,Nat.cast_add,Nat.cast_one]
  rw [add_assoc (p:ℝ),one_add_one_eq_two]
  field_simp
  ring

theorem eqL (a g h d : ℝ) :
    Endpoint.L (1/4) a g h d =
      (∫ x, err ![a,g,h] d 0 x ∂inputLaw 3 (3/4)) := by
  have hs : 0 ≤ (3:ℝ)/4 := by norm_num
  have ht : (3:ℝ)/4 ≤ 1 := by norm_num
  have hq : 0 ≤ (1:ℝ)/4 := by norm_num
  have hu : (1:ℝ)/4 ≤ 1 := by norm_num
  have hf : 1 - (1:ℝ)/4 = 3/4 := by norm_num
  have hr := Endpoint.R_eq hq hu
  rw [hf] at hr
  rw [integral_split_coord hs ht (0:Fin 3) (err_cont _ _ _)]
  simp only [err,Fin.insertNth_apply_same,insert_affine,hr]
  rw [integral_split_coord hs ht (0:Fin 2) (by unfold affineRow; fun_prop)]
  simp only [insert_affine]
  simp only [affineRow,Fin.sum_univ_one,Function.comp_apply]
  unfold Endpoint.L Endpoint.T
  rw [hf]
  have aux : ∀ z : ℝ, (∫ y, Endpoint.R (1/4) a (g*y+(h*z+d)) ∂coordinateLaw (3/4)) =
      (∫ y, Endpoint.R (1/4) a (g*y+(d+h*z)) ∂coordinateLaw (3/4)) := fun z => by rw [add_comm (h*z)]
  simp_rw [aux]
  symm
  exact marginal_integral hs ht 0 (f:=fun z => ∫ y, Endpoint.R (1/4) a (g*y+(d+h*z))
    ∂coordinateLaw (3/4)) (by apply Endpoint.contE; unfold Function.uncurry; fun_prop)

set_option maxHeartbeats 2000000 in
theorem row {a b : ℝ} (ha : 0 < a) (hb : b ∈ Icc (0:ℝ) (1/2)) :
    Endpoint.L (1/4) a (-a/2) (-a/2) (a*b) = 1/12 + a^2 * H b - 2*a*C b := by
  have hs : 0 ≤ (3:ℝ)/4 := by norm_num
  have ht : (3:ℝ)/4 ≤ 1 := by norm_num
  have hg : -a/2 ≠ 0 := by linarith
  have he : ![a,-a/2,-a/2] ∘ (0 : Fin 3).succAbove = fun _ => -a/2 := by
    funext i
    fin_cases i <;> rfl
  rw [eqL,err_exact hs ht,moment_step hs ht (by decide : 0 < 2) _ _ 0,mixed_step hs ht]
  simp only [Matrix.cons_val_zero,he,ha.ne',if_false,two (by decide : 0 < 2) hg,
    two (by decide : 0 < 3) hg]
  obtain ⟨h0,h1⟩ := hb
  have hh := mul_nonneg ha.le h0
  have hl := mul_le_mul_of_nonneg_left h1 ha.le
  have ar (x : ℝ) (hx : 0 ≤ x) : relu x = x := by simp [relu,hx]
  have br (x : ℝ) (hx : x ≤ 0) : relu x = 0 := by simp [relu,hx]
  simp only [ar (a*b) hh,ar (a+a*b) (by linarith),br (-a/2+a*b) (by linarith),
    br (-a/2+(-a/2+a*b)) (by linarith),ar (-a/2+(a+a*b)) (by linarith),
    ar (-a/2+(-a/2+(a+a*b))) (by linarith)]
  unfold H C
  norm_num
  field_simp
  ring

#print axioms eqL
#print axioms row
end
end MAIS.O4.V2.Pencil
