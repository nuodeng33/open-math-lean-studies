import ReselectInput

open Finset
open scoped Classical
noncomputable section
namespace Reselection

open PoleSequence (large_mul)

variable {z : ℕ → ℝ} {α : ℝ} {L Q : ℕ} {j p : ℕ → ℕ}


/-- Look L steps past the witness itself, not past its budget.
The slope denominator can always be taken at most L. -/
theorem Tail.sharp (t : Tail z j p Q L α) :
    ∃ a b H n : ℕ, 0 < a ∧ 0 < b ∧ b ≤ L ∧ α*b=a ∧ 0 < H ∧ Q ≤ n ∧
      ∀ m ≥ n, b*p m + H = a*j m := by
  obtain ⟨a,b,H,n,_,hb,_,he,_,hn,hm⟩ := t.exact
  let m := j n+L
  have hv : n ≤ m := (t.position n hn).2.2.le
  have hx := t.position m (hn.trans hv)
  have hj : j n < j m := by unfold m at *;omega
  have hc : j m-j n ≤ L := by unfold m at *;omega
  have hx' (i : ℕ) (hi : n ≤ i) : α*j i-(p i:ℝ) = (H:ℝ)/b := by
    apply (eq_div_iff (Nat.cast_pos.mpr hb).ne').mpr
    have h' : (b:ℝ)*p i+H = (a:ℝ)*j i := by exact_mod_cast hm i hi
    rw [← he] at h'
    linarith
  have h0 := hx' n le_rfl
  have he' : α*((j m-j n:ℕ):ℝ) = (p m:ℝ)-p n := by
    rw [Nat.cast_sub hj.le]
    linarith [hx' m hv]
  have hb' := Nat.sub_pos_of_lt hj
  have hp : p n < p m := Nat.cast_lt.mp
    (sub_pos.mp (he' ▸ mul_pos t.positive (Nat.cast_pos.mpr hb')))
  rw [← Nat.cast_sub hp.le] at he'
  have hlt := t.below_line hb' he' hn
  refine ⟨p m-p n,j m-j n,_,n,Nat.sub_pos_of_lt hp,hb',hc,he',Nat.sub_pos_of_lt hlt,hn,?_⟩
  intro i hi
  have hs := congrArg (fun x : ℝ => x*((j m-j n:ℕ):ℝ)) ((hx' i hi).trans h0.symm)
  change (α*j i-p i)*_=(α*j n-p n)*_ at hs
  have hu : (((j m-j n:ℕ):ℝ)*p i) + ((p m-p n:ℕ):ℝ)*j n =
      ((p m-p n:ℕ):ℝ)*j i + ((j m-j n:ℕ):ℝ)*p n := by
    rw [← he']
    linarith
  have hu' : (j m-j n)*p i+(p m-p n)*j n=(p m-p n)*j i+(j m-j n)*p n := by
    exact_mod_cast hu
  omega


end Reselection
end
