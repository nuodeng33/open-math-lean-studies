import KSFinalJets

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}


theorem X_cross_Y (d : ℚ) (i j : Fin 3) :
    leftAxis d i * rightAxis d j = rightAxis d j * leftAxis d i :=
  TwoPairs.disjoint _ _ _ _ (eV_anti d _ _ (sample_orthogonal i).1.symm)
    (eV_anti d _ _ (ia_ne_ib i.succ j.succ)) (eV_anti d 2 1 (by decide))
    (eV_anti d _ _ (sample_orthogonal j).2.2.2.1)

theorem left_cross (d : ℚ) (i j : Fin 3) (h : i ≠ j) :
    leftAxis d i * leftAxis d j = -(leftAxis d j * leftAxis d i) := by
  have hb : eV d 2 * eV d 2 = 1 := by
    rw [eV_square,(sample_weights d i).2.1,one_smul]
  have h1 := (sample_orthogonal j).2.2.1
  have h2 := (sample_orthogonal i).2.2.1
  have h3 : negFirst i ≠ negFirst j :=
    ia_ne i.succ j.succ (fun e => h (Fin.succ_injective _ e))
  rw [leftAxis,leftAxis,posB,U,U,TwoPairs.common_right _ _ _ hb (eV_anti d _ _ h1),
    TwoPairs.common_right _ _ _ hb (eV_anti d _ _ h2),eV_anti d _ _ h3,neg_neg]

theorem bracket_vanish (x y z : QMat) (hx : x*z=z*x) (hy : y*z=z*y) :
    br z (br x y) = 0 := by
  have h (a b : QMat) (ha : a*z=z*a) (hb : b*z=z*b) :
      a*b*z=z*(a*b) := by rw [mul_assoc,hb,← mul_assoc,ha,mul_assoc]
  rw [br,br,mul_sub,sub_mul,h _ _ hx hy,h _ _ hy hx,sub_self]

theorem twice_left (x y : QMat) (r : ℚ) (hx : x*x=r • (1:QMat))
    (hy : y*x= -(x*y)) : br x (br y x) = (-4*r) • y := by
  have hh : x*y= -(y*x) := by rw [hy,neg_neg]
  have hw : br y x = (2:ℚ) • (y*x) := by rw [br,hh,sub_neg_eq_add,two_smul]
  have h := double_bracket y x y r hx hw hh
  rw [show br y x = -br x y by rw [br,br,neg_sub],br_neg_right,neg_mul,neg_smul,h]

theorem recover_pair {R : ℚ → Submodule ℚ QMat} (hd : 0 < d)
    (hr : ∀ t, closed (R t))
    (i j : Fin 3) (hj : j ≠ i)
    (a : jet R (leftAxis d i) (rightAxis d i))
    (b : jet R (leftAxis d j) (rightAxis d j)) :
    rightAxis d i ∈ attainable R := by
  have hi := a.bracket b hr
  have h1 := (br_eq _ _).mpr (X_cross_Y d i j)
  have h2 := (br_eq _ _).mpr (X_cross_Y d j i).symm
  rw [h1,h2,add_zero] at hi
  have hh := b.bracket hi hr
  rw [twice_left _ _ _ (left_sq _ _) (left_cross d _ _ hj.symm),
    show br (leftAxis d j) 0=0 by rw [br,mul_zero,zero_mul,sub_zero],
    bracket_vanish _ _ _ (X_cross_Y d i j) (X_cross_Y d j j),add_zero] at hh
  have hp : 0 < weight3 d j := by unfold weight3;split <;> positivity
  exact a.isolate hh (mul_ne_zero (by norm_num) hp.ne')

theorem recover_next {R : ℚ → Submodule ℚ QMat} (hd : 0 < d)
    (hr : ∀ t, closed (R t))
    (h : ∀ i, jet R (leftAxis d i) (rightAxis d i)) (i : Fin 3) :
    rightAxis d i ∈ attainable R := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact recover_pair hd hr i j hj (h i) (h j)

theorem from_two_layers (hd : 0<d) (R : ℚ → Submodule ℚ QMat)
    (hr : ∀ t, closed (R t)) (hb : ∀ t, R t ≤ rotations d)
    (hp : P d∈attainable R) (h : ∀ i, jet R (leftAxis d i) (rightAxis d i)) :
    ∀ᶠ t in 𝓝 (0:ℚ), t ≠ 0 → R t = rotations d := by
  apply eventual_span _ R hb
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,hij,rfl⟩
  have hc := attainable_closed R hr
  exact star_all d _ hc (complete_star d _ hc hp
    (fun k => ⟨(h k).position,recover_next hd hr h k⟩)) i j hij

end Budget
end
end KSFinal
