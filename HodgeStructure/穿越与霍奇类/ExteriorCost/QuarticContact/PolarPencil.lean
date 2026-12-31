import PolarGrid
import PolarRadical
import Mathlib.Tactic.NormNum

namespace QuarticContact

variable {K : Type*} [Field K]

def frm (a b : K) (i j : ℕ) := (entry true i j : K)*a + (entry false i j : K)*b

theorem poly0 (a b : K) :
    pf (frm a b 0 1) (frm a b 0 2) (frm a b 0 3) (frm a b 1 2) (frm a b 1 3) (frm a b 2 3) =
    (37420645278965760000:K)*a^2 + (-760138678433111040000:K)*a*b + (122924563010016768000:K)*b^2 := by
  unfold pf frm
  rw [grid01.1, grid01.2, grid02.1, grid02.2, grid03.1, grid03.2, grid12.1, grid12.2, grid13.1, grid13.2, grid23.1, grid23.2]
  push_cast
  ring

theorem poly1 (a b : K) :
    pf (frm a b 0 1) (frm a b 0 2) (frm a b 0 4) (frm a b 1 2) (frm a b 1 4) (frm a b 2 4) =
    (1285677126571364352000:K)*a^2 + (1963040430003609600000:K)*a*b + (-746061871631440896000:K)*b^2 := by
  unfold pf frm
  rw [grid01.1, grid01.2, grid02.1, grid02.2, grid04.1, grid04.2, grid12.1, grid12.2, grid14.1, grid14.2, grid24.1, grid24.2]
  push_cast
  ring

theorem poly2 (a b : K) :
    pf (frm a b 0 1) (frm a b 0 3) (frm a b 0 4) (frm a b 1 3) (frm a b 1 4) (frm a b 3 4) =
    (90468177172402176000:K)*a^2 + (910323540931553280000:K)*a*b + (37785864848481792000:K)*b^2 := by
  unfold pf frm
  rw [grid01.1, grid01.2, grid03.1, grid03.2, grid04.1, grid04.2, grid13.1, grid13.2, grid14.1, grid14.2, grid34.1, grid34.2]
  push_cast
  ring

variable [CharZero K]

theorem dual (a b : K) (p : (37420645278965760000:K)*a^2 + (-760138678433111040000:K)*a*b + (122924563010016768000:K)*b^2 = 0)
    (q : (1285677126571364352000:K)*a^2 + (1963040430003609600000:K)*a*b + (-746061871631440896000:K)*b^2 = 0)
    (r : (90468177172402176000:K)*a^2 + (910323540931553280000:K)*a*b + (37785864848481792000:K)*b^2 = 0) :
    a=0 ∧ b=0 := by
  have hd : (238461722791883469859306705951950181077025327184609280000000000 : K) ≠ 0 := by norm_num
  have reduce : ∀ x : K, 238461722791883469859306705951950181077025327184609280000000000 * x^2=0 → x=0 :=
    fun _ eq => sq_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_left hd)
  constructor <;> apply reduce
  · linear_combination (753332865117777209021307197671342080000000:K)*p + (140623620836119394469442880439582720000000:K)*q + (325804598102067699982644154639319040000000:K)*r
  · linear_combination (992789464936994098180678513286184960000000:K)*p + (-102833254950374057482334162481315840000000:K)*q + (1050751151483070017606017659520942080000000:K)*r

theorem polar (a b : K) (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ k : Fin 5, ∀ x y : Fin 5 → K,
      radical (frm a b 0 1) (frm a b 0 2) (frm a b 0 3) (frm a b 0 4) (frm a b 1 2) (frm a b 1 3) (frm a b 1 4) (frm a b 2 3) (frm a b 2 4) (frm a b 3 4) x →
      radical (frm a b 0 1) (frm a b 0 2) (frm a b 0 3) (frm a b 0 4) (frm a b 1 2) (frm a b 1 3) (frm a b 1 4) (frm a b 2 3) (frm a b 2 4) (frm a b 3 4) y →
      x k = y k → x = y := by
  apply injective
  rw [poly0,poly1,poly2]
  by_contra! hh
  obtain ⟨ha,hb⟩ := dual a b hh.1 hh.2.1 hh.2.2
  exact hn.elim (fun h => h ha) (fun h => h hb)

end QuarticContact
