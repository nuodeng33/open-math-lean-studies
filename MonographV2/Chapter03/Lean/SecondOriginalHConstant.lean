import BRowPack
import SecondFiniteReciprocalLeading

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

theorem centered_mul_fifth {P Q : R[X]} {m n : ℕ}
    (hp : Centered P m) (hq : Centered Q n) (hm : 5 ≤ m) (hn : 5 ≤ n) :
    (P*Q).coeff (m+n-5) = P.coeff (m-5) + P.coeff (m-2)*Q.coeff (n-3) +
      P.coeff (m-3)*Q.coeff (n-2)+Q.coeff (n-5) := by
  rw [coeff_mul_top_five hp.degree.le hq.degree.le hm hn,
    hp.top,hq.top,hp.prev (by omega),hq.prev (by omega)]
  ring

variable [Nontrivial R]

theorem original_slot27 {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12) :
    let V := vOf Y T
    Y.coeff 27 = 2*T.coeff 7+2*T.coeff 10*T.coeff 9+
      2*T.coeff 10*V.coeff 5+2*T.coeff 9*V.coeff 6+V.coeff 3 := by
  let V := vOf Y T
  have hv : Centered V 8 := v_top hy ht
  have hr := rem_bound (p:=Y) ht.monic ht.degree (by decide : 0<12)
  have hp : (pOf Y T).natDegree < 12 := p_bound ht
  have he : (T * pOf Y T).natDegree < 27 := natDegree_mul_le.trans_lt (by rw [ht.degree];omega)
  have hd : Y.coeff 27 = (T*T*V).coeff 27 := by
    have h := congrArg (fun p : R[X] => p.coeff 27) (v_decompose Y T)
    change (Y%ₘT+T*pOf Y T+T*T*vOf Y T).coeff 27=Y.coeff 27 at h
    rw [coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (Y%ₘT).natDegree < 27),
      coeff_eq_zero_of_natDegree_lt he,zero_add,zero_add] at h
    exact h.symm
  have hs := finite_centered_mul_offset23 ht ht (by decide) (by decide)
  have h₅ := centered_mul_fifth ht ht (by decide) (by decide)
  have h₂ := centered_mul_fifth (ht.mul ht) hv (by decide) (by decide)
  change (T*T*V).coeff 27 = (T*T).coeff 19 + (T*T).coeff 22*V.coeff 5 +
    (T*T).coeff 21*V.coeff 6 + V.coeff 3 at h₂
  dsimp only
  change Y.coeff 27 = 2*T.coeff 7+2*T.coeff 10*T.coeff 9+
    2*T.coeff 10*V.coeff 5+2*T.coeff 9*V.coeff 6+V.coeff 3
  rw [hd,h₂,h₅,hs.1,hs.2]
  ring

theorem original_slot7 {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) :
    let V := vOf Y T
    let W := wOf Y T
    T.coeff 7 = V.coeff 3 + W.coeff 2*V.coeff 5 + W.coeff 1*V.coeff 6 := by
  let V := vOf Y T
  let W := wOf Y T
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have ht' : T = lOf Y T+V*W := (modByMonic_add_div T V).symm
  have he := congrArg (fun p : R[X] => p.coeff 7) ht'
  change T.coeff 7=(lOf Y T+V*W).coeff 7 at he
  rw [coeff_add,hl,zero_add,(VW_slots hv hw).2.2] at he
  change T.coeff 7 = V.coeff 3+W.coeff 2*V.coeff 5+W.coeff 1*V.coeff 6
  rw [he]
  ring

variable [Algebra ℚ R]

/-- The actual leading coefficient H, without requiring a nonzero
coefficient of the source, the section, or either polynomial remainder. -/
theorem actual_second_H_constant {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    V.coeff 6=Y.coeff 30-2*w.a ∧ V.coeff 5=Y.coeff 29-2*w.b ∧
    W.coeff 2=3*w.a-Y.coeff 30 ∧ W.coeff 1=3*w.b-Y.coeff 29 ∧
    3*hOf Y T=120*w.a*w.b-45*(w.a*Y.coeff 29+w.b*Y.coeff 30)+16*Y.coeff 30*Y.coeff 29+Y.coeff 27 := by
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  have h : SectionOK Y w T := sectionT_ok hy w
  have hq : Centered (Y/ₘT) 20 := div_centered hy h.cent (by decide) (by decide)
  have u := finite_centered_div_offset23 hy h.cent (by decide) (by decide)
  have v := finite_centered_div_offset23 hq h.cent (by decide) (by decide)
  have t := finite_centered_div_offset23 h.cent (v_top hy h.cent) (by decide) (by decide)
  have h6 : V.coeff 6 = Y.coeff 30-2*w.a := by
    change ((Y/ₘT)/ₘT).coeff 6 = _
    rw [v.1,u.1,h.a]
    ring
  have h5 : V.coeff 5 = Y.coeff 29-2*w.b := by
    change ((Y/ₘT)/ₘT).coeff 5 = _
    rw [v.2,u.2,h.b]
    ring
  have h2 : W.coeff 2 = 3*w.a-Y.coeff 30 := by
    have he : W.coeff 2 = T.coeff 10-V.coeff 6 := t.1
    rw [he,h6,h.a];ring
  have h1 : W.coeff 1 = 3*w.b-Y.coeff 29 := by
    have he : W.coeff 1 = T.coeff 9-V.coeff 5 := t.2
    rw [he,h5,h.b];ring
  refine ⟨h6,h5,h2,h1,?_⟩
  have he : Y.coeff 27 = 2*T.coeff 7+2*T.coeff 10*T.coeff 9+
      2*T.coeff 10*V.coeff 5+2*T.coeff 9*V.coeff 6+V.coeff 3 := original_slot27 hy h.cent
  have h7 : T.coeff 7=V.coeff 3+W.coeff 2*V.coeff 5+W.coeff 1*V.coeff 6 :=
    original_slot7 hy h.cent h.L7
  change 3*(V.coeff 3-V.coeff 6*W.coeff 1-V.coeff 5*W.coeff 2+2*W.coeff 2*W.coeff 1) = _
  rw [he,h7,h.a,h.b,h6,h5,h2,h1]
  ring

theorem actual_second_wbar_high {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let U := wbar (secV Y w) (secW Y w)
    U.coeff 2=2*Y.coeff 30-5*w.a ∧ U.coeff 1=2*Y.coeff 29-5*w.b := by
  have h := actual_second_H_constant hy w
  dsimp only [wbar,secV,secW]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  norm_num [h.1,h.2.1,h.2.2.1,h.2.2.2.1]
  constructor <;> ring

#print axioms original_slot27
#print axioms original_slot7
#print axioms actual_second_H_constant
#print axioms actual_second_wbar_high
end
end MultiplicationBudget.BRowBridge
