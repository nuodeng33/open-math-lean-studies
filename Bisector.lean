module

public import O3Caps

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

variable {u v : Dir E} {w : E} {c a b d h ε : ℝ}

structure Bisector (u v : Dir E) (c : ℝ) (w : E) : Prop where
  pos : 0 < c
  small : c < 1
  unit : ‖w‖ = 1
  eq : (u:E) + (v:E) = (2*c) • w

theorem bisector (u v : Dir E) (h : -1 < ⟪(u:E),(v:E)⟫) (h' : ⟪(u:E),(v:E)⟫ < 1) :
    Bisector u v (‖(u:E)+(v:E)‖/2) (direction ((u:E)+(v:E))) := by
  have hs := norm_add_sq_real (u:E) (v:E)
  rw [unit_norm,unit_norm] at hs
  have hp : 0 < ‖(u:E)+(v:E)‖ := by nlinarith [norm_nonneg ((u:E)+(v:E))]
  exact ⟨by positivity,by nlinarith,dir_norm hp,by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    dir_scale hp]⟩

theorem Bisector.angles (hb : Bisector u v c w) : ⟪w,(u:E)⟫ = c ∧ ⟪w,(v:E)⟫ = c := by
  have hsum := congrArg (fun x : E => ⟪w,x⟫) hb.eq
  try dsimp at hsum
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hb.unit] at hsum
  have hd := congrArg (fun x : E => ⟪x,(u:E)-(v:E)⟫) hb.eq
  try dsimp at hd
  rw [inner_add_left,real_inner_smul_left,inner_sub_right,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,unit_norm,unit_norm,
    real_inner_comm (v:E) (u:E)] at hd
  have he := (mul_eq_zero.mp (show 2*c * (⟪w,(u:E)⟫ - ⟪w,(v:E)⟫) = 0 from by linarith)).resolve_left
    (mul_ne_zero (by norm_num) hb.pos.ne')
  constructor <;> linarith

theorem Bisector.pair (hb : Bisector u v c w) (ha : 0 < a) (he : 0 < ε)
    (hh : h ≤ c*ε/4) (hb' : b ∈ Icc a (a*(1+h))) (hd : d ∈ Icc a (a*(1+h)))
    (hy : y = b • (u:E) + d • (v:E)) :
    2*a*c ≤ ‖y‖ ∧ ‖direction y - w‖ ≤ ε/2 := by
  have hc := hb.pos
  have hy' : 2*a*c ≤ ‖y‖ := by
    have hl := cs w y
    rw [hb.unit,one_mul] at hl
    apply le_trans _ hl
    rw [hy,inner_add_right,real_inner_smul_right,real_inner_smul_right,hb.angles.1,hb.angles.2]
    nlinarith [hb'.1,hd.1]
  refine ⟨hy',?_⟩
  have ht : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy'
  have e : y - (2*a*c) • w = (b-a) • (u:E) + (d-a) • (v:E) := by
    rw [hy,show 2*a*c = a*(2*c) by ring,mul_smul,← hb.eq,smul_add,sub_smul,sub_smul]
    abel
  have hr : ‖y - (2*a*c) • w‖ ≤ 2*a*h := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb'.1),
      abs_of_nonneg (sub_nonneg.mpr hd.1),unit_norm,unit_norm]
    nlinarith [hb'.2,hd.2]
  have hr' : ‖y‖ - 2*a*c ≤ 2*a*h := by
    have h0 := (norm_sub_norm_le y ((2*a*c) • w)).trans hr
    rwa [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*a*c),hb.unit,mul_one] at h0
  apply le_of_mul_le_mul_left _ ht
  rw [← Real.norm_of_nonneg ht.le,← norm_smul,smul_sub,dir_scale ht]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((2*a*c) • w) _).trans ?_
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hy'),hb.unit,
    Real.norm_of_nonneg ht.le]
  nlinarith [mul_le_mul_of_nonneg_left hh ha.le,mul_le_mul_of_nonneg_right hy' he.le]

theorem Bisector.merge (hb : Bisector u v c w) {t : Dir E}
    (he : ε ≤ (1-c)/2) (ht : ‖(t:E)-w‖ ≤ ε) :
    Merges u v t ε ((1-c)/2) := by
  have hc := hb.pos
  have hc' := hb.small
  have hm : (1-c)/2 ≤ (2*c)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg c]
  have hu (s : Dir E) (hs : ⟪w,(s:E)⟫ = c) : ⟪(t:E),(s:E)⟫ ≤ 1 - (1-c)/2 := by
    have h := cs ((t:E)-w) (s:E)
    rw [inner_sub_left,hs,unit_norm] at h
    linarith
  refine ⟨⟨_,_,hm,hm,?_⟩,hu u hb.angles.1,hu v hb.angles.2⟩
  rw [dist_eq_norm,← smul_add,hb.eq,inv_smul_smul₀ (by positivity : 2*c ≠ 0)]
  exact ht

theorem separated_from_pair (ha : lam ≤ a/4) (hl : 0 < lam)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hr : a ≤ ‖y‖) (hy : ‖direction y - w‖ ≤ ε/2)
    (hz : Minimizes lam y U z) (hn : ∀ j, 0 < z j → ¬ ‖(U j:E)-w‖ ≤ ε) :
    lam*a*ε^2/16 ≤ loss lam y U - radial lam ‖y‖ := by
  have hd (i) (hi : 0 < z i) : ⟪direction y,(U i:E)⟫ ≤ 1-ε^2/8 := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (U i:E) (direction y) w
    rw [norm_sub_rev (U i:E) (direction y)] at ht
    have hu : ε/2 < ‖direction y - (U i:E)‖ := by linarith [not_le.mp (hn i hi)]
    have hs := pow_le_pow_left₀ (by positivity) hu.le 2
    rw [norm_sub_sq_real,dir_norm (by linarith),unit_norm] at hs
    linarith
  exact le_trans (by ring_nf; exact le_rfl)
    (alignment_gap hl ha (by nlinarith) (by nlinarith) hr hz hd)

#print axioms Bisector.pair
#print axioms Bisector.merge
#print axioms separated_from_pair
end Dictionary
