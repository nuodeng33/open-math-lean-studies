import Ch4.Triple

/-! The 16+8 comparison retains the specified short factor even when the
five-product approximants themselves are uncentered. -/
namespace MultiplicationBudget.JointDensity
open Set Polynomial ABCCommon PairPrefix
noncomputable section

def Tilt (W : Space ℝ) (m : ℕ) (a : ℝ) : Prop :=
  ∀ f ∈ W, f.Monic → f.natDegree = m → f.nextCoeff = a

theorem Tilt.product {V W : Space ℝ} {m n k : ℕ} {a b : ℝ}
    (v : Tilt V m a) (w : Tilt V n b) (cap : Cap V k) (step : Via V m n W)
    (high : k+1 < m+n) : Tilt W (m+n) (a+b) := by
  intro p hp mp dp
  obtain ⟨f,hf,g,hg,mf,mg,df,dg,rfl⟩ := step
  rw [high_prev cap hp (by omega) mp (mf.mul mg),mf.nextCoeff_mul mg,
    v _ hf mf df,w _ hg mg dg]

theorem Tilt.old {V W : Space ℝ} {m n k d : ℕ} {a : ℝ}
    (v : Tilt V d a) (cap : Cap V k) (step : Via V m n W)
    (high : k < m+n) (low : d < m+n) : Tilt W d a := by
  intro p hp mp dp
  exact v p (step.cut cap high hp (dp.trans_lt low)) mp dp

theorem other_tilt {Y : Space ℝ} {D : ℝ[X]} (h : Other Y) (hd : D ∈ Y)
    (dd : D.natDegree = 8) :
    ∃ a : ℝ, Tilt Y 8 a ∧ Tilt Y 24 (a+a+a) ∧ Cap Y 24 := by
  obtain ⟨A,W,h₃,h₄,h₅⟩ := h
  have ha : Cap A 8 := h₃.cap
  have hw : Cap W 16 := h₄.cap ha (by decide)
  have hd₀ := h₅.cut hw (by decide) hd (by omega)
  obtain ⟨b,H,t⟩ := three_tower h₃ (h₄.cut ha (by decide) hd₀ (by omega)) (by omega)
  have h8 : Tilt A 8 (2*b) := fun _ h₁ h₂ h₃' => tilt8 t h₁ h₂ h₃'
  have h16 := h8.product h8 ha h₄ (by decide)
  have h8' := h8.old ha h₄ (by decide) (by decide)
  exact ⟨2*b,h8'.old hw h₅ (by decide) (by decide),
    h16.product h8' hw h₅ (by decide),h₅.cap hw (by decide)⟩

theorem shared_other {P D : ℝ[X]} (h : otherPair P D) (mp : P.Monic) (md : D.Monic)
    (dp : P.natDegree = 24) (dd : D.natDegree = 8) :
    P.nextCoeff / 24 = D.nextCoeff / 8 := by
  obtain ⟨_,hy,hp,hd⟩ := h
  obtain ⟨a,h8,h24,_⟩ := other_tilt hy hd dd
  rw [h8 _ hd md dd,h24 _ hp mp dp]
  ring

theorem scalar_retains_octic {Y Z : Space ℝ} {Q D : ℝ[X]} (h : Other Y)
    (hd : D ∈ Y) (md : D.Monic) (dd : D.natDegree = 8)
    (last : Via Y 24 8 Z) (hq : Q ∈ Z) (mq : Head 32 Q) :
    Head 8 D ∧ drops 32 Q = 4 • drops 8 D := by
  obtain ⟨a,h8,h24,hcap⟩ := other_tilt h hd dd
  have ht := h24.product h8 hcap last (by decide) Q hq mq.monic mq.degree
  have hm : Head 8 D := head_of_tilt md dd (by decide) (by
    rw [h8 _ hd md dd]
    linarith [mq.prev (by decide)])
  exact ⟨hm,(alt_scalar_drops h hd hm last hq mq.monic mq.degree).2⟩

theorem supports_other : Supports 24 8 otherPair := by
  rintro P D ⟨Y,h,hp,hd⟩ ep ed hn hm
  have hu : unit 24 P ∈ Y := Y.smul_mem _ hp
  have hv : unit 8 D ∈ Y := Y.smul_mem _ hd
  obtain ⟨mp,dp⟩ := unit_top ep hn
  obtain ⟨md,dd⟩ := unit_top ed hm
  have he := shared_other ⟨Y,h,hu,hv⟩ mp md dp dd
  rw [normal,normal,drift_eq (by decide) ep hn,drift_eq (by decide) ed hm]
  norm_num
  rw [he]
  obtain ⟨A,W,h₃,h₄,h₅⟩ := h
  let t := -((unit 8 D).nextCoeff / 8)
  exact ⟨move t Y,⟨move t A,move t W,move_grow _ h₃,BCScalar.moved_via _ h₄,
    BCScalar.moved_via _ h₅⟩,move_row _ hu,move_row _ hv⟩

theorem supports_free : Supports 24 8 Pair := by
  intro P D h ep ed hn hm
  obtain ⟨mp,dp⟩ := unit_top ep hn
  obtain ⟨md,dd⟩ := unit_top ed hm
  have huv : Pair (unit 24 P) (unit 8 D) := scale_B _ _ h
  have he : (unit 24 P).nextCoeff / 24 = (unit 8 D).nextCoeff / 8 := by
    rcases (unrestricted_pair dp dd).mp huv with ha | hb
    · exact sharedC ha mp md dp dd
    exact shared_other hb mp md dp dd
  rw [normal,normal,drift_eq (by decide) ep hn,drift_eq (by decide) ed hm]
  norm_num
  rw [he]
  exact move_B _ huv

theorem closed_fifth_options {P D : ℝ[X]} (hp : Head 24 P) (hd : Head 8 D) :
    (vec 24 P,vec 8 D) ∈ closure (joint 24 8 Pair) ↔
      (vec 24 P,vec 8 D) ∈ closure (joint 24 8 Pair12) ∨
      (vec 24 P,vec 8 D) ∈ closure (joint 24 8 otherPair) := by
  have e : normalized 24 8 Pair = normalized 24 8 Pair12 ∪ normalized 24 8 otherPair := by
    ext v
    constructor
    · rintro ⟨F,G,hf,hg,hfg,rfl⟩
      rcases (unrestricted_pair hf.degree hg.degree).mp hfg with ha | hb
      · exact Or.inl ⟨_,_,hf,hg,ha,rfl⟩
      exact Or.inr ⟨_,_,hf,hg,hb,rfl⟩
    rintro (⟨F,G,hf,hg,hfg,rfl⟩ | ⟨F,G,hf,hg,hfg,rfl⟩)
    · exact ⟨_,_,hf,hg,(unrestricted_pair hf.degree hg.degree).mpr (.inl hfg),rfl⟩
    exact ⟨_,_,hf,hg,(unrestricted_pair hf.degree hg.degree).mpr (.inr hfg),rfl⟩
  rw [normalization_iff supports_free (by decide) (by decide) hp hd,e,closure_union,
    normalization_iff supportsC (by decide) (by decide) hp hd,
    normalization_iff supports_other (by decide) (by decide) hp hd]
  rfl

theorem continuous_drops (n : ℕ) : Continuous (fun v : PairPrefix.Coeff n => drops n (fromVec n v)) :=
  (cont_read n _).prodMk ((cont_read n _).prodMk
    ((cont_read n _).sub ((cont_read n _).mul (cont_read n _))))

theorem closed_alt_drops {P D : ℝ[X]} (hp : Head 24 P) (hd : Head 8 D)
    (h : (vec 24 P,vec 8 D) ∈ closure (joint 24 8 otherPair)) :
    drops 24 P = 3 • drops 8 D := by
  let Z : Set PairCReal.Ordinary := {v |
    drops 24 (fromVec 24 v.1) = 3 • drops 8 (fromVec 8 v.2)}
  have hc : IsClosed Z := isClosed_eq ((continuous_drops 24).comp continuous_fst)
    (((continuous_drops 8).comp continuous_snd).const_smul (3:ℕ))
  have hs : normalized 24 8 otherPair ⊆ Z := by
    rintro _ ⟨F,G,hf,hg,hfg,rfl⟩
    simpa only [Z,mem_ofPred_eq,fromVec_vec hf.degree.le,fromVec_vec hg.degree.le]
      using alt_pair_drops hf hg hfg
  have hm := closure_minimal hs hc (normalized_mem supports_other (by decide) (by decide) hp hd h)
  simpa only [Z,mem_ofPred_eq,fromVec_vec hp.degree.le,fromVec_vec hd.degree.le] using hm

theorem overlap_closed {P D : ℝ[X]} (hp : Head 24 P) (hd : Head 8 D)
    (ha : (vec 24 P,vec 8 D) ∈ closure (joint 24 8 otherPair))
    (hc : (vec 24 P,vec 8 D) ∈ closure (joint 24 8 Pair12)) :
    let p := PairCReal.solveBase P D
    p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0 :=
  shared_prefix_singular (closed_alt_drops hp hd ha) ((PairCReal.joint_iff hp hd).mp hc).1

#print axioms Tilt
#print axioms Tilt.product
#print axioms Tilt.old
#print axioms other_tilt
#print axioms shared_other
#print axioms scalar_retains_octic
#print axioms supports_other
#print axioms supports_free
#print axioms closed_fifth_options
#print axioms continuous_drops
#print axioms closed_alt_drops
#print axioms overlap_closed
end
end MultiplicationBudget.JointDensity
