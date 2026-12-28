module

public import StructureCompetition.BinaryForms.ExtraRoot

/-! Delete an active endpoint by a single directional derivative and determine its two neighboring signs. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {b x : ℝ} {S : Finset ℝ} {w : ℝ → ℝ}

theorem erase_endpoint (d : ℕ) {q : ℝ} (hq : q∈S) (a : ℝ → ℝ) :
    mixture d S (incline (d+1) q a)=mixture d (S.erase q) (incline (d+1) q a) := by
  rw [mixture,mixture,Finset.sum_erase_eq_sub hq]
  simp [incline]

theorem active_sweep (h : Lift d P b S w) (hx : x∈S) (q : ℝ) :
    sweep d q (traceForm d P) x = d*sin (x-q)*traceForm d P x := by
  rw [sweep_apply,(trace_derivative h.form x).deriv,
    contact_stationary h.form h.unit.le (h.sign _ hx),mul_zero,add_zero]

theorem eq_of_signed {u v : ℝ} (hu : |u|=1) (hv : |v|=1) (hp : 0<u*v) : u=v := by
  rcases eq_or_eq_neg_of_abs_eq hu with h|h <;>
    rcases eq_or_eq_neg_of_abs_eq hv with g|g <;> rw [h,g] at hp ⊢ <;> norm_num at *

theorem Lift.endpoint (h : Lift (d+1) P b S w)
    (hc : 3≤S.card) (hq : b+π∈S) (hn : (S.erase (b+π)).Nonempty) :
    (-1:ℝ)^(d+1) * traceForm (d+1) P ((S.erase (b+π)).min' hn) =
      traceForm (d+1) P ((S.erase (b+π)).max' hn) := by
  let q := b+π
  let T := S.erase q
  let f := traceForm (d+1) P
  let a := incline (d+1) q (fun x => w x*f x)
  let r := fun x => (↑(d+1):ℝ)*sin (x-q)
  have ht : 1<T.card := by rw [show T=S.erase (b+π) from rfl,Finset.card_erase_of_mem hq];omega
  have loc (x) (hx : x∈T) : x∈Ioo b (b+π) :=
    let l := h.loc x (Finset.mem_of_mem_erase hx)
    ⟨l.1,lt_of_le_of_ne l.2 (Finset.mem_erase.mp hx).1⟩
  have he : sweep (d+1) q f=traceForm d (mixture d T a) := by
    change sweep (d+1) q (traceForm (d+1) P)=_
    conv_lhs => rw [h.repr,sweep_mixture,erase_endpoint d hq]
  have rneg (x) (hx : x∈T) : r x<0 :=
    mul_neg_of_pos_of_neg (by positivity)
      (sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr (loc x hx).2)
        (by unfold q;linarith only [(loc x hx).1]))
  have match' (x) (hx : x∈T) : 0<a x*traceForm d (mixture d T a) x := by
    have hs := Finset.mem_of_mem_erase hx
    rw [←he,active_sweep h hs q]
    change 0<r x*(w x*f x)*(r x*f x)
    have nz := mul_ne_zero (rneg x hx).ne (h.sign _ hs).ne
    linarith only [mul_pos (h.pos x hs) (sq_pos_of_ne_zero nz)]
  have zero : traceForm d (mixture d T a) (b+π)=0 := by
    rw [←he,active_sweep h hq q,show b+π-q=0 by unfold q;ring,sin_zero,mul_zero,zero_mul]
  let i := T.min' hn
  let j := T.max' hn
  have hi : i∈T := T.min'_mem hn
  have hj : j∈T := T.max'_mem hn
  have si := Finset.mem_of_mem_erase hi
  have sj := Finset.mem_of_mem_erase hj
  have key : (-1:ℝ)^d*(r i*(w i*f i))*(r j*(w j*f j))<0 :=
    forced_closing ht loc match' zero hn
  have pos := mul_pos (mul_pos_of_neg_of_neg (rneg _ hi) (rneg _ hj))
    (mul_pos (h.pos _ si) (h.pos _ sj))
  refine eq_of_signed ?_ (h.sign j sj) ?_
  · rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact h.sign _ si
  change 0<(-1:ℝ)^(d+1)*f i*f j
  rw [pow_succ]
  apply pos_of_mul_pos_right _ pos.le
  linarith only [key]

end
end StructureCompetition.BinaryForms
