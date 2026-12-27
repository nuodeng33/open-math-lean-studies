import FirstPoleFreeUpper
import FirstPoleWideMeasure

/-! The first two auxiliary quotients as explicit low-degree polynomials. All statements are identities in the original field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6300000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Linear
section
variable {Q T V W L P : K[X]}

def firstQuot (W L : K[X]) :=
  C (L.coeff 6)*X^2+C (L.coeff 5)*X+C (L.coeff 4-W.coeff 2*L.coeff 6)

def secondBase (V W L : K[X]) := wbar V W*W-V+firstQuot W L
def secondHead (V W : K[X]) :=
  W.coeff 0+(V.coeff 6-W.coeff 2)*W.coeff 2-V.coeff 4

theorem coeff_action (V W R : K[X]) {i : ℕ} (hi : 4 ≤ i) :
    (wbar V W*R).coeff i=R.coeff (i-4)+(V.coeff 6-W.coeff 2)*R.coeff (i-2)+
      (V.coeff 5-W.coeff 1)*R.coeff (i-1) := by
  have e : wbar V W=X^4+C (V.coeff 6-W.coeff 2)*X^2+C (V.coeff 5-W.coeff 1)*X^1 :=
    by rw [wbar,pow_one]
  rw [e,add_mul,add_mul]
  simp only [mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',
    ite_eq_left hi,ite_eq_left (by omega : 2 ≤ i),ite_eq_left (by omega : 1 ≤ i)]

theorem coeff_action_three (V W R : K[X]) :
    (wbar V W*R).coeff 3=(V.coeff 6-W.coeff 2)*R.coeff 1+
      (V.coeff 5-W.coeff 1)*R.coeff 2 := by
  rw [wbar,add_mul,add_mul]
  norm_num [-map_sub,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',coeff_X_mul]

theorem coeff_first (V W L : K[X]) {i : ℕ} (hi : 2 ≤ i) :
    (firstQuot W L*V).coeff i=L.coeff 6*V.coeff (i-2)+L.coeff 5*V.coeff (i-1)+
      (L.coeff 4-W.coeff 2*L.coeff 6)*V.coeff i := by
  have e : firstQuot W L=C (L.coeff 6)*X^2+C (L.coeff 5)*X^1+
      C (L.coeff 4-W.coeff 2*L.coeff 6) := by rw [firstQuot,pow_one]
  rw [e,add_mul,add_mul]
  simp only [mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',
    ite_eq_left hi,ite_eq_left (by omega : 1 ≤ i)]

theorem first_degree (W L : K[X]) : (firstQuot W L).natDegree≤2 := by
  unfold firstQuot
  compute_degree!

theorem expand_one (v : Centered V 8) (l : L.natDegree≤6)
    (p : P.natDegree≤11) (q : P+T*V=Q)
    (g : T=L+V*W) (p10 : P.coeff 10=0) (p9 : P.coeff 9=V.coeff 6*P.coeff 11) :
    let U := wbar V W
    let Z := firstQuot W L
    shiftH1 Q V U=U*W+Z ∧ shiftR1 Q V U=U*(L+freeQuot V P)-Z*V := by
  intro U Z
  let R := U*(L+freeQuot V P)-Z*V
  have uq : U.natDegree≤4 := (wbar_top V W).degree.le
  have fq : (freeQuot V P).natDegree≤3 := by unfold freeQuot; compute_degree!
  have cap : R.natDegree≤10 := bound_sub_same
    (natDegree_mul_le.trans (Nat.add_le_add uq (bound_add_same l (fq.trans (by decide)))))
    (natDegree_mul_le.trans (Nat.add_le_add (first_degree W L) v.degree.le))
  have r10 : R.coeff 10=0 := by
    unfold R U Z
    rw [coeff_sub,coeff_action (i:=10) V W (L+freeQuot V P) (by decide),coeff_first (i:=10) V W L (by decide)]
    norm_num [coeff_eq_zero_above fq (by decide : 3<6),coeff_eq_zero_above fq (by decide : 3<8),coeff_eq_zero_above fq (by decide : 3<9),
      coeff_eq_zero_above l (by decide : 6<8),coeff_eq_zero_above l (by decide : 6<9),
      coeff_eq_zero_above v.degree.le (by decide : 8<9),
      coeff_eq_zero_above v.degree.le (by decide : 8<10),v.top]
  have r9 : R.coeff 9=0 := by
    unfold R U Z
    rw [coeff_sub,coeff_action (i:=9) V W (L+freeQuot V P) (by decide),coeff_first (i:=9) V W L (by decide)]
    norm_num [coeff_eq_zero_above fq (by decide : 3<5),coeff_eq_zero_above fq (by decide : 3<7),coeff_eq_zero_above fq (by decide : 3<8),
      coeff_eq_zero_above l (by decide : 6<7),coeff_eq_zero_above l (by decide : 6<8),
      coeff_eq_zero_above v.degree.le (by decide : 8<9),v.top,
      show V.coeff 7=0 from v.prev (by decide)]
  have r8 : R.coeff 8=0 := by
    unfold R U Z
    rw [coeff_sub,coeff_action (i:=8) V W (L+freeQuot V P) (by decide),coeff_first (i:=8) V W L (by decide)]
    norm_num [coeff_eq_zero_above fq (by decide : 3<4),coeff_eq_zero_above fq (by decide : 3<6),coeff_eq_zero_above fq (by decide : 3<7),
      coeff_eq_zero_above l (by decide : 6<7),v.top,
      show V.coeff 7=0 from v.prev (by decide)]
    ring
  have d9 : R.natDegree≤9 := degree_drop_of_coeff cap r10 (by decide)
  have d8 : R.natDegree≤8 := degree_drop_of_coeff d9 r9 (by decide)
  have d7 : R.natDegree≤7 := degree_drop_of_coeff d8 r8 (by decide)
  have h := zeroth_quotient v p q p10 p9
  have eq : R+V*(U*W+Z)=U*shiftH0 Q V := by
    rw [h,g]
    unfold R
    ring
  exact div_modByMonic_unique (U*W+Z) R v.monic
    ⟨eq,degree_lt_of_bound d7 v.monic v.degree (by decide)⟩

#print axioms coeff_action
#print axioms coeff_first
#print axioms expand_one
end

section
variable {Q V W L : K[X]}

theorem base_degree (v : Centered V 8) (w : Centered W 4) (L : K[X]) :
    (secondBase V W L).natDegree≤4 ∧
      (secondBase V W L).coeff 4=secondHead V W := by
  let Z := wbar V W*W-V
  have d : Z.natDegree≤8 := bound_sub_same
    (natDegree_mul_le.trans (Nat.add_le_add (wbar_top V W).degree.le w.degree.le)) v.degree.le
  have a : Z.coeff 8=0 := by
    unfold Z
    rw [coeff_sub,coeff_action (i:=8) V W W (by decide)]
    norm_num [w.top,v.top,coeff_eq_zero_above w.degree.le (by decide : 4<6),
      coeff_eq_zero_above w.degree.le (by decide : 4<7)]
  have b : Z.coeff 7=0 := by
    unfold Z
    rw [coeff_sub,coeff_action (i:=7) V W W (by decide)]
    norm_num [show W.coeff 3=0 from w.prev (by decide),show V.coeff 7=0 from v.prev (by decide),
      coeff_eq_zero_above w.degree.le (by decide : 4<5),
      coeff_eq_zero_above w.degree.le (by decide : 4<6)]
  have c : Z.coeff 6=0 := by
    unfold Z
    rw [coeff_sub,coeff_action (i:=6) V W W (by decide)]
    norm_num [w.top,coeff_eq_zero_above w.degree.le (by decide : 4<5)]
  have e : Z.coeff 5=0 := by
    unfold Z
    rw [coeff_sub,coeff_action (i:=5) V W W (by decide)]
    norm_num [show W.coeff 3=0 from w.prev (by decide),w.top]
  have d7 : Z.natDegree≤7 := degree_drop_of_coeff d a (by decide)
  have d6 : Z.natDegree≤6 := degree_drop_of_coeff d7 b (by decide)
  have d5 : Z.natDegree≤5 := degree_drop_of_coeff d6 c (by decide)
  have d4 : Z.natDegree≤4 := degree_drop_of_coeff d5 e (by decide)
  refine ⟨bound_add_same d4 ((first_degree W L).trans (by decide)),?_⟩
  rw [secondBase,coeff_add,coeff_eq_zero_above (first_degree W L) (by decide : 2<4),
    add_zero,coeff_sub,coeff_action (i:=4) V W W (by decide)]
  norm_num [secondHead,show W.coeff 3=0 from w.prev (by decide)]

theorem expand_two (v : Centered V 8) (w : Centered W 4)
    (q : shiftH1 Q V (wbar V W)=wbar V W*W+firstQuot W L) :
    let U := wbar V W
    let a := secondHead V W
    let P := secondBase V W L
    shiftH2 Q V U=U+C a ∧ shiftR2 Q V U=U*P-C a*V := by
  intro U a P
  obtain ⟨d,h⟩ := base_degree v w L
  let R := U*P-C a*V
  have g : R.natDegree≤8 := bound_sub_same
    (natDegree_mul_le.trans (Nat.add_le_add (wbar_top V W).degree.le d))
    ((natDegree_C_mul_le ..).trans v.degree.le)
  have f : R.coeff 8=0 := by
    unfold R U a P
    rw [coeff_sub,coeff_C_mul,coeff_action (i:=8) V W (secondBase V W L) (by decide)]
    norm_num [v.top,h,coeff_eq_zero_above d (by decide : 4<6),coeff_eq_zero_above d (by decide : 4<7)]
  have cap : R.natDegree≤7 := degree_drop_of_coeff g f (by decide)
  have e : R+V*(U+C a)=U*shiftH1 Q V U := by
    unfold R U P secondBase
    rw [q]
    ring
  exact div_modByMonic_unique (U+C a) R v.monic
    ⟨e,degree_lt_of_bound cap v.monic v.degree (by decide)⟩

#print axioms base_degree
#print axioms expand_two
end

end Linear
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
