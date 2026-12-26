import Ch4.Alternatives

/-! Chapter 4 §4.2. The short factor remains fixed. The three logarithmic
drops are at offsets two, three and five from the leading monomial. -/
namespace MultiplicationBudget.JointDensity
open Set Polynomial ABCCommon PairPrefix
noncomputable section

abbrev Triple := ℝ × ℝ × ℝ
def drops (n : ℕ) (p : ℝ[X]) : Triple :=
  (p.coeff (n-2),p.coeff (n-3),p.coeff (n-5) - p.coeff (n-2)*p.coeff (n-3))

theorem drops_mul {m n : ℕ} {f g : ℝ[X]} (hm : 5 ≤ m) (hn : 5 ≤ n)
    (hf : Head m f) (hg : Head n g) :
    drops (m+n) (f*g) = drops m f + drops n g := by
  have r2 := PairCReal.reflected_product (k:=2) hf.degree.le hg.degree.le (by omega)
  have r3 := PairCReal.reflected_product (k:=3) hf.degree.le hg.degree.le (by omega)
  have r5 := PairCReal.reflected_product (k:=5) hf.degree.le hg.degree.le (by omega)
  have h (k : ℕ) (hk : k ≤ 5) : revAt m k = m-k := revAt_le (by omega)
  have h' (k : ℕ) (hk : k ≤ 5) : revAt n k = n-k := revAt_le (by omega)
  norm_num [Finset.sum_range_succ,coeff_reflect,
    h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),
    h' 0 (by decide),h' 1 (by decide),h' 2 (by decide),h' 3 (by decide),h' 4 (by decide),h' 5 (by decide),
    hf.top,hg.top,hf.center,hg.center] at r2 r3 r5
  ext <;> simp only [drops,Prod.fst_add,Prod.snd_add,r2,r3,r5] <;> ring

theorem drops_low {m k : ℕ} {f g : ℝ[X]} (h : (f-g).natDegree ≤ k) (hk : k+5 < m) :
    drops m f = drops m g := by
  have he (i : ℕ) (hi : k < i) : f.coeff i = g.coeff i := by
    have hh := coeff_eq_zero_of_natDegree_lt (h.trans_lt hi)
    rwa [coeff_sub,sub_eq_zero] at hh
  rw [drops,drops,he (m-2) (by omega),he (m-3) (by omega),he (m-5) (by omega)]

def Level (V : Space ℝ) (m : ℕ) (D : ℝ[X]) (r : ℕ) : Prop :=
  ∀ f ∈ V, f.Monic → f.natDegree = m → Head m f ∧ drops m f = r • drops 8 D

theorem Level.old {V W : Space ℝ} {m r a b k : ℕ} {D : ℝ[X]}
    (v : Level V m D r) (cap : Cap V k) (step : Via V a b W)
    (high : k < a+b) (low : m < a+b) : Level W m D r := by
  intro f hf mf df
  exact v f (step.cut cap high hf (df.trans_lt low)) mf df

theorem Level.product {V W : Space ℝ} {m n k r s : ℕ} {D : ℝ[X]}
    (v : Level V m D r) (w : Level V n D s) (cap : Cap V k) (step : Via V m n W)
    (hm : 5 ≤ m) (hn : 5 ≤ n) (high : k+5 < m+n) : Level W (m+n) D (r+s) := by
  intro p hp mp dp
  obtain ⟨f,hf,g,hg,mf,mg,df,dg,he⟩ := step.represent cap (by omega) hp mp dp
  obtain ⟨hf',ef⟩ := v f hf mf df
  obtain ⟨hg',eg⟩ := w g hg mg dg
  have hlow := cap _ he
  have hc := (hf'.mul hg' (by omega) (by omega)).add
    (g:=p-f*g) (by omega)
  rw [add_sub_cancel] at hc
  refine ⟨hc,?_⟩
  rw [drops_low hlow high,drops_mul hm hn hf' hg',ef,eg,add_smul]

theorem octic_level {A : Space ℝ} {D : ℝ[X]} (ha : Grow 3 A) (hd : D ∈ A)
    (hd' : Head 8 D) : Level A 8 D 1 := by
  obtain ⟨b,H,t⟩ := three_tower ha hd (by rw [hd'.degree]; decide)
  have e := tilt8 t hd hd'.monic hd'.degree
  rw [hd'.prev (by decide)] at e
  have he : b = 0 := by linarith
  subst b
  have ha' := equiv_U t hd hd'
  intro f hf mf df
  have hc : Head 8 f := head_of_tilt mf df (by decide)
    ((tilt8 t hf mf df).trans (mul_zero _))
  have hl : f-D ∈ E := high_rep grow_E.cap (ha' ▸ hf)
    (by rw [df]; decide) mf hd'.monic
  have hcap : (f-D).natDegree ≤ 4 := grow_E.cap _ hl
  have h6 := coeff_eq_zero_of_natDegree_lt (hcap.trans_lt (by decide : 4 < 6))
  have h5 := coeff_eq_zero_of_natDegree_lt (hcap.trans_lt (by decide : 4 < 5))
  have h3 := E_cubic hl
  simp only [coeff_sub,sub_eq_zero] at h6 h5 h3
  refine ⟨hc,?_⟩
  norm_num [drops,h6,h5,h3]

theorem alt_levels {Y : Space ℝ} {D : ℝ[X]} (h : Other Y) (hd : D ∈ Y) (he : Head 8 D) :
    Level Y 24 D 3 ∧ Level Y 8 D 1 ∧ Cap Y 24 := by
  obtain ⟨A,W,h₃,h₄,h₅⟩ := h
  have ca : Cap A 8 := h₃.cap
  have cw : Cap W 16 := h₄.cap ca (by decide)
  have hw := h₅.cut cw (by decide) hd (by rw [he.degree]; decide)
  have ha := h₄.cut ca (by decide) hw (by rw [he.degree]; decide)
  have h8 := octic_level h₃ ha he
  have h16 : Level W 16 D 2 := h8.product h8 ca h₄ (by decide) (by decide) (by decide)
  have h8' := h8.old ca h₄ (by decide) (by decide)
  exact ⟨h16.product h8' cw h₅ (by decide) (by decide) (by decide),
    h8'.old cw h₅ (by decide) (by decide),h₅.cap cw (by decide)⟩

theorem alt_pair_drops {P D : ℝ[X]} (hp : Head 24 P) (hd : Head 8 D) (h : otherPair P D) :
    drops 24 P = 3 • drops 8 D := by
  obtain ⟨_,hy,hp',hd'⟩ := h
  exact ((alt_levels hy hd' hd).1 _ hp' hp.monic hp.degree).2

theorem alt_scalar_drops {Y Z : Space ℝ} {Q D : ℝ[X]} (h : Other Y) (hd : D ∈ Y)
    (he : Head 8 D) (last : Via Y 24 8 Z) (hq : Q ∈ Z) (mq : Q.Monic)
    (dq : Q.natDegree = 32) : Head 32 Q ∧ drops 32 Q = 4 • drops 8 D := by
  obtain ⟨h24,h8,cap⟩ := alt_levels h hd he
  exact h24.product h8 cap last (by decide) (by decide) (by decide) Q hq mq dq

theorem shared_prefix_singular {P D : ℝ[X]} (h : drops 24 P = 3 • drops 8 D)
    (hh : PairCReal.HeadOK P D) :
    let p := PairCReal.solveBase P D
    p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0 := by
  have h₂ : P.coeff 22 = 3 * D.coeff 6 := by
    simpa [drops,nsmul_eq_mul] using congrArg Prod.fst h
  have h₃ : P.coeff 21 = 3 * D.coeff 5 := by
    simpa [drops,nsmul_eq_mul] using congrArg (fun z => z.2.1) h
  have h₅ : PairCReal.drop5 P 24 = 3 * PairCReal.drop5 D 8 := by
    simpa [PairCReal.drop5,drops,nsmul_eq_mul] using congrArg (fun z => z.2.2) h
  rw [PairCReal.HeadOK,PairCReal.quartD,PairCReal.quartE,h₂,h₃,h₅] at hh
  norm_num [PairCReal.drop5] at hh
  simp only [PairCReal.solveBase,PairPrefix.data,PairCReal.quartD,PairCReal.quartE,h₂,h₃]
  change D.coeff 6-2*(3*D.coeff 6/2-D.coeff 6)=0 ∧
    D.coeff 5-2*(3*D.coeff 5/2-D.coeff 5)=0 ∧
    residue D (3*D.coeff 6/2-D.coeff 6) (3*D.coeff 5/2-D.coeff 5)=0
  refine ⟨by ring,by ring,?_⟩
  unfold residue
  linarith only [hh]

theorem overlap_obstruction {P D : ℝ[X]} (hp : Head 24 P) (hd : Head 8 D)
    (h : otherPair P D)
    (hc : (vec 24 P, vec 8 D) ∈ closure (joint 24 8 Pair12)) :
    let p := PairCReal.solveBase P D
    p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0 :=
  shared_prefix_singular (alt_pair_drops hp hd h) ((PairCReal.joint_iff hp hd).mp hc).1

#print axioms Triple
#print axioms drops
#print axioms drops_mul
#print axioms drops_low
#print axioms Level
#print axioms Level.old
#print axioms Level.product
#print axioms octic_level
#print axioms alt_levels
#print axioms alt_pair_drops
#print axioms alt_scalar_drops
#print axioms shared_prefix_singular
#print axioms overlap_obstruction
end
end MultiplicationBudget.JointDensity
