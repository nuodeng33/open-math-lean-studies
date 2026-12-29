import OddScore

noncomputable section
namespace OddCube
variable {V W : Type}

variable {n : ℕ}

theorem scoreVanish {M D r c : ℝ} (h : D ≤ M)
    (e : score M M r c = score M D r r) : score M D r r = 0 := by
  by_cases g : 0 ≤ c*r
  · rw [←e]
    simp [score,max_eq_left (neg_nonpos.mpr g)]
  have hg : c*r < 0 := lt_of_not_ge g
  have hh : 0 ≤ r*r := mul_self_nonneg _
  simp only [score,max_eq_right (neg_nonneg.mpr hg.le),max_eq_left (neg_nonpos.mpr hh),
    sub_self,zero_add,add_zero] at e
  have et := congrArg (fun y : ℝ => y*r) e
  change -(c*r)*c*r = (M-D)*r*r at et
  exfalso
  have t : -(c*r) * c * r < 0 := by
    rw [mul_assoc]
    exact mul_neg_of_pos_of_neg (neg_pos.mpr hg) hg
  exact t.not_ge (et.symm ▸ (by rw [mul_assoc]; exact mul_nonneg (sub_nonneg.mpr h) hh :
    0 ≤ (M-D)*r*r))

theorem scoreRecover {M D r c : ℝ} (h : D ≤ M) (hc : c ≠ 0)
    (e : score M D r c = 0) : M = D ∧ 0 ≤ c*r := by
  unfold score at e
  have h0 := (mul_eq_zero.mp e).resolve_right hc
  have h1 : 0 ≤ max 0 (-(c*r)) := le_max_left _ _
  have h2 : -(c*r) ≤ max 0 (-(c*r)) := le_max_right _ _
  constructor <;> linarith

theorem allWinners {D C : Row n} {x : Domain n} {E : ℝ}
    (hb : ∃ i, D i x ≤ E)
    (ht : ∀ i, D i x ≤ E → D i x = E ∧ C i x ≠ 0)
    (he : ∀ i, adjusted D C i x = adjusted D C 0 x) :
    ∀ i, D i x = E ∧ 0 < C i x * C 0 x := by
  obtain ⟨k,hk⟩ := highest_has D x
  have hm : E = highest D x := by
    obtain ⟨j,hj⟩ := hb
    have hh : score (highest D x) (highest D x) (C 0 x) (C k x) =
        score (highest D x) (D 0 x) (C 0 x) (C 0 x) := by
      rw [hk]
      simpa only [adjusted,hk] using he k
    have hz := scoreVanish (highest_ge D x 0) hh
    have g := ht j hj
    have zz : score (highest D x) (D j x) (C 0 x) (C j x) = 0 := (he j).trans hz
    exact g.1.symm.trans (scoreRecover (highest_ge D x j) g.2 zz).1.symm
  have hgo (i) := ht i ((highest_ge D x i).trans_eq hm.symm)
  have hz : adjusted D C 0 x = 0 := by
    simp [adjusted,score,←hm,(hgo 0).1,max_eq_left (neg_nonpos.mpr (mul_self_nonneg (C 0 x)))]
  intro i
  have hw := scoreRecover (highest_ge D x i) (hgo i).2
    (show score _ _ (C 0 x) _ = 0 from (he i).trans hz)
  exact ⟨(hgo i).1, hw.2.lt_of_ne (mul_ne_zero (hgo i).2 (hgo 0).2).symm⟩

end OddCube
