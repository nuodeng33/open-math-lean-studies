import ObWalsh

namespace FullRows
open Finset
variable {k : ℕ}

def incident (x y : Bit k) : ℤ := if sign x y = 1 then 0 else 1

theorem incidence (x y : Bit k) : sign x y = 1 - 2 * incident x y := by
  have h := unit_sign x y
  have hz : sign x y = 1 ∨ sign x y = -1 :=
    or_iff_not_imp_left.mpr (fun hn => by
      have l : (sign x y - 1)*(sign x y + 1)=0 := by linarith
      have m := (mul_eq_zero.mp l).resolve_left (sub_ne_zero.mpr hn)
      omega)
  rcases hz with hz|hz <;> simp [incident,hz]

theorem omit_off (f : Bit k → ℤ) (h : f (off k) = 0) :
    ∑ x : Mark k, f x.val = ∑ x, f x := by
  have l := Fintype.sum_subtype_add_sum_subtype (fun x => x=off k) f
  let : Fintype {x // x=off k} := Subtype.fintype (fun x => x=off k)
  have e : ∑ x : {x // x=off k}, f x.val = 0 :=
    sum_eq_zero fun i _ => i.property.symm ▸ h
  calc
    _ = (∑ x : {x // x=off k}, f x.val) + ∑ x : Mark k, f x.val := by rw [e,zero_add]
    _ = _ := l

theorem col_weight (h : ℕ) (hk : 2^k = 4*h) (y : Mark k) :
    ∑ x : Mark k, incident x.val y.val = 2*(h:ℤ) := by
  rw [omit_off (fun t => incident t y.val) (by simp [incident,sign,letter,off])]
  have e := zero_sign y
  simp only [incidence,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  rw [show Fintype.card (Bit k)=4*h by simp [Bit,hk]] at e
  omega

theorem gram {h : ℕ} (hk : 2^k=4*h) (y z : Mark k) :
    (∑ x : Mark k, incident x.val y.val * incident x.val z.val) =
    (h:ℤ) + if y=z then (h:ℤ) else 0 := by
  by_cases e : y=z
  · subst z
    have f (x : Mark k) : incident x.val y.val * incident x.val y.val =
        incident x.val y.val := by unfold incident; split <;> decide
    rw [sum_congr rfl (fun x _ => f x),col_weight h hk,ite_eq_left rfl]
    omega
  rw [omit_off (fun x => incident x y.val * incident x z.val)
    (by simp [incident,sign,letter,off]),ite_eq_right e]
  have a := zero_inner (show y.val ≠ z.val from fun w => e (Subtype.ext w))
  have g (x : Bit k) : sign x y.val * sign x z.val =
      4 * (incident x y.val * incident x z.val) - 1 + sign x y.val + sign x z.val := by
    rw [incidence x y.val,incidence x z.val]; ring
  simp only [g,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    nsmul_eq_mul,mul_one,zero_sign y,zero_sign z] at a
  rw [show Fintype.card (Bit k)=4*h by simp [Bit,hk]] at a
  omega

end FullRows
