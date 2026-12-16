import MAISO4Digits
/-! # Soundness of a compact positive-coefficient check -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

namespace Pack
open Finset

def passes (p n : Tag) : Bool :=
  let m := mask 8821
  p.mass ≤ Wd && n.mass ≤ Wd && n.code ≤ p.code + m &&
    (((p.code+m-n.code) &&& m) == m)

theorem topbit {P N J : ℕ} {i : ℕ} (hi : i < J)
    (h : (P+mask J-N) &&& mask J = mask J) :
    (P+mask J-N).testBit (255+256*i) = true := by
  have hh := congrArg (fun v => Nat.testBit v (255+256*i)) h
  simpa only [Nat.testBit_and,mask_hi hi,Bool.and_true] using hh

theorem lower_tail {u v p n g m : ℕ} (hv : v ≤ m) (hg : n ≤ g) :
    v+n ≤ u+p+(g+m) := by omega

theorem upper_tail {u v p n g m f R : ℕ} (hu : 8*u ≤ f) (hm : 3*m < 2*f)
    (he : R + (v+n) = u+p+(g+m)) (hpn : p+f ≤ n) : R < g := by omega

theorem smallbit {K i R : ℕ} (h : K ≡ R [MOD B^(i+1)]) (hR : R < Gd*B^i) :
    K.testBit (255+256*i) = false := by
  have hRlt : R < B^(i+1) := hR.trans_le (by
    rw [pow_succ,Nat.mul_comm (B^i) B]
    exact Nat.mul_le_mul_right _ (by decide +kernel : Gd ≤ B))
  have hm : K % B^(i+1) = R := Eq.trans h (Nat.mod_eq_of_lt hRlt)
  have h₀ : R.testBit (255+256*i) = false :=
    Nat.testBit_lt_two_pow (by rw [pow_add,pow_mul]; exact hR)
  rw [← hm,show B^(i+1) = 2^(256*(i+1)) by rw [pow_mul]; rfl,
    Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and] at h₀
  exact h₀

set_option maxHeartbeats 800000 in
theorem nonneg_digit {P N J : ℕ} {i : ℕ} (hi : i < J)
    (hn : N ≤ P + mask J)
    (h : (P+mask J-N) &&& mask J = mask J)
    {p n u v s t : ℕ} (hp : P = u + p * B^i + s*B^(i+1))
    (hq : N = v + n * B^i + t*B^(i+1))
    (hu : 8*u ≤ B^i) (hv : v ≤ mask i) (hw : n ≤ Wd) :
    n ≤ p := by
  by_contra! hpn
  obtain ⟨j,hj⟩ := mask_split hi
  let K := P+mask J-N
  have hK : K+N = P + mask J := Nat.sub_add_cancel hn
  have hG : n * B^i ≤ Gd * B^i := Nat.mul_le_mul_right _ (hw.trans (by decide +kernel : Wd ≤ Gd))
  have hR : v + n*B^i ≤ u + p*B^i + (Gd*B^i + mask i) := lower_tail hv hG
  let R := u + p*B^i + (Gd*B^i + mask i) - (v+n*B^i)
  have hR' : R + (v + n*B^i) = u + p*B^i + (Gd*B^i + mask i) :=
    Nat.sub_add_cancel hR
  have hRsmall : R < Gd*B^i := by
    have hpn' := Nat.mul_le_mul_right (B^i) hpn
    change (p+1)*B^i ≤ n*B^i at hpn'
    rw [Nat.succ_mul] at hpn'
    exact upper_tail hu (mask_small i) hR' hpn'
  have he : K + (v+n*B^i) + t*B^(i+1) = R + (v+n*B^i) + (s+j)*B^(i+1) := by
    rw [add_assoc K,←hq,hK,hp,hj,hR']
    ring
  have hmod : K ≡ R [MOD B^(i+1)] := by
    apply Nat.ModEq.add_right_cancel' (v+n*B^i)
    have he' := congrArg (fun a => a % B^(i+1)) he
    simpa only [Nat.add_mul_mod_self_right] using he'
  have hk : K.testBit (255+256*i) = true := topbit hi h
  rw [smallbit hmod hRsmall] at hk
  contradiction

theorem sound {P N : Tag} {s t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hp : Rep x y z w 20 P s) (hn : Rep x y z w 20 N t)
    (hc : passes P N = true) : t ≤ s := by
  obtain ⟨α,ia,m,c,h,k,l,r⟩ := hp
  obtain ⟨β,ib,n,f,h',k',l',r'⟩ := hn
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨⟨hc,hf⟩,hN⟩,hcmp⟩ := hc
  rw [l] at hc; rw [l'] at hf
  rw [r,r',read_value n f h',read_value m c h]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (by unfold Ex.val; positivity)
  apply Nat.cast_le.mpr
  obtain ⟨u,s,hu,_,hp⟩ := digits m c hc i
  obtain ⟨v,t,_,hv,hn⟩ := digits n f hf i
  exact nonneg_digit (mem_range.mp hi) hN hcmp (k.trans hp) (k'.trans hn) hu hv
    ((coeff_le n f i).trans hf)

#print axioms sound
end Pack

end
end MAIS.O4.Dense
