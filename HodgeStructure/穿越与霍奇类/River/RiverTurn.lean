import RiverSkew

namespace FieldShape
open Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem odd_ann {t b : Box ι} (hr : t*tᵀ=1)
    {n : ℕ} (hn : Odd n) (ht : t^n=1) (h : (t+tᵀ)*b = 0) : b=0 := by
  have hs : (t*t)*b = -b := by
    have hx := congrArg (fun y => t*y) h
    simp only [add_mul,mul_add,←mul_assoc,hr,one_mul,mul_zero] at hx
    exact eq_neg_of_add_eq_zero_left hx
  have hh : ∀ i : ℕ, (t*t)^i*b = (-1)^i*b := by
    intro i
    induction i with
    | zero => simp
    | succ i hi => rw [pow_succ,mul_assoc,hs,mul_neg,hi,pow_succ,mul_neg_one,neg_mul]
  have he := hh n
  rw [←pow_two,←pow_mul,Nat.mul_comm,pow_mul,ht,one_pow,one_mul,hn.neg_pow,one_pow,neg_one_mul] at he
  ext i j
  have ha := congrArg (fun x => x i j) he
  change b i j = - b i j at ha
  change b i j = 0
  linarith

theorem resolve_step {t c : Box ι} (hl : tᵀ*t=1) (hr : t*tᵀ=1)
    {n : ℕ} (hn : Odd n) (ht : t^n=1)
    (hc : rim t*c=c*rim t) (he : c*skew t = -(skew t*c)) :
    c*t = tᵀ*c := by
  have hh : (t+tᵀ)*c=c*(t+tᵀ) := by
    simpa only [rim,sub_mul,mul_sub,one_mul,mul_one,sub_left_inj] using hc
  have hk : skew t = (t+tᵀ)*(t-tᵀ) := by
    rw [add_mul,mul_sub,mul_sub,hl,hr,skew]
    abel
  rw [hk,←mul_assoc,←hh,mul_assoc,mul_assoc] at he
  have he' : c*(t-tᵀ) + (t-tᵀ)*c = 0 := by
    apply odd_ann hr hn ht
    rw [mul_add,he,neg_add_cancel]
  have hz : c*t-tᵀ*c + (c*t-tᵀ*c) = 0 := by
    calc
      _ = (c*(t-tᵀ)+(t-tᵀ)*c) + (c*(t+tᵀ)-(t+tᵀ)*c) := by noncomm_ring
      _ = 0 := by rw [he',hh,sub_self,zero_add]
  ext i j
  have hm := congrArg (fun x => x i j) hz
  change ((c*t) i j - (tᵀ*c) i j) + ((c*t) i j - (tᵀ*c) i j) = 0 at hm
  linarith

end
end FieldShape
