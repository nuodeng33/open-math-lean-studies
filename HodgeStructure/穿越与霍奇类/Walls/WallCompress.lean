import WallArc

noncomputable section
open PowerSeries
namespace FourTests

variable {a : Arc} {e : ℕ} {t : PS} {q : Wall → ℕ}

theorem arc_finite (hp : a.xyz.order = ↑(5*e)) :
    ∃ p q r s : ℕ, a.x₁.order = ↑p ∧ a.x₂.order = ↑q ∧
      a.x₃.order = ↑r ∧ a.x₄.order = ↑s ∧ p+q+r+s = 5*e := by
  simp only [Arc.xyz, order_mul] at hp
  have ht : a.x₁.order+a.x₂.order+a.x₃.order+a.x₄.order ≠ ⊤ := by rw [hp]; exact ENat.natCast_ne_top _
  simp only [ne_eq, ENat.add_eq_top, not_or] at ht
  have he := ENat.natCast_toNat ht.1.1.1
  have hf := ENat.natCast_toNat ht.1.1.2
  have hg := ENat.natCast_toNat ht.1.2
  have hh := ENat.natCast_toNat ht.2
  refine ⟨_,_,_,_,he.symm,hf.symm,hg.symm,hh.symm, ?_⟩
  rw [← he, ← hf, ← hg, ← hh, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add] at hp
  exact ENat.natCast_inj.mp hp

theorem charge (p q r s e : ℕ) (sum : p+q+r+s = 5*e) (h : Wall) :
    ∃ u v : ℤ, |u|+|v| ≤ (e : ℤ) ∧
      ∀ i : Wall, ((expense e p q r s + 3*e + terms p q r s h i : ℕ) : ℤ)
                        ≤ target e h u v i := by
  obtain ⟨u,v,hlen,hedit⟩ := clipped (p-q) (r-s) e (Int.natCast_nonneg e)
  refine ⟨u,v,hlen, fun i => ?_⟩
  have hb := shift_bound h i (p-q) (r-s) u v
  rw [hedit] at hb
  have ha := difference_bound p q e
  have hc := difference_bound r s e
  unfold target
  rw [Nat.cast_add, t_eval]
  unfold expense
  have h1 : min e p = min p e := min_comm ..
  have h2 : min e q = min q e := min_comm ..
  have h3 : min e r = min r e := min_comm ..
  have h4 : min e s = min s e := min_comm ..
  omega

theorem compress (ht : t.order = ↑e) (hq : a.valid t q) :
    ∃ h : Wall, ∃ u v : ℤ, |u|+|v| ≤ (e : ℤ) ∧ ∀ i, (q i : ℤ) ≤ target e h u v i := by
  by_cases hx : a.xyz.order = ↑(5*e)
  · obtain ⟨p,l,r,s,hp,hl,hr,hs,hsum⟩ := arc_finite hx
    obtain ⟨h,hm⟩ := pick_mark ht a.y
    obtain ⟨m,hm,hm'⟩ := ENat.le_natCast_iff.mp hm
    obtain ⟨u,v,huv,hc⟩ := charge p l r s e hsum h
    refine ⟨h,u,v,huv,fun i => ?_⟩
    have hq' := (hq.2 i).1 h
    rw [measured ht hp hl hr hs hm i, ENat.natCast_le_natCast] at hq'
    exact (Int.ofNat_le.mpr (show q i ≤ expense e p l r s + 3*e + terms p l r s h i
      by omega)).trans (hc i)
  · refine ⟨.a,0,0,by simp, fun i => ?_⟩
    have hg := ENat.natCast_le_natCast.mp (((hq.2 i).2.1).trans (gate ht hx))
    simp only [target, payoff, mul_zero, add_zero]
    omega

theorem bounded_payoff {u v : ℤ} {h : Wall} (huv : |u| + |v| ≤ (e : ℤ)) (i : Wall) :
    0 ≤ target e h u v i ∧ target e h u v i ≤ 91*e := by
  have hb := pay_bound h i u v
  have ha := pay_bound h i (-u) (-v)
  simp only [abs_neg, payoff, mul_neg] at ha hb
  unfold target payoff
  omega

end FourTests
