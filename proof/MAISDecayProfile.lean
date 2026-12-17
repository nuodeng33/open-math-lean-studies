module

public import MAISDecayTests

@[expose] public section

/-! The finite group action reduces the whole output-gradient test on
every cell to a single row of its error Markov kernel, averaged over
the stabilizer. This is valid also for the non-doubly-transitive pair action. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay
open scoped Classical
variable {X : Type} [MulAction S5 X] {x : X} {f : S5 → ℝ} {q u k r : ℝ}

def channel (f : S5 → ℝ) (x y : X) :=
  ∑ s : S5, if s • x = y then prior f s else 0

def countAction (X : Type) [MulAction S5 X] (q : ℝ) :=
  ∀ x y : X, freq (fun s => s • x = y) = 120*q

structure Profile (x : X) (f : S5 → ℝ) (q u : ℝ) : Prop where
  count : countAction X q
  center : channel f x x = 1-u
  outgoing : ∀ t, t ≠ x → q*u < channel f x t
  incoming : ∀ t, t ≠ x → q*u < channel f t x
  averaged : ∀ z t, t ≠ z →
    (∑ a : S5, if a • x = z then channel f x (a⁻¹ • t) else 0) = 120*q*(q*u/(1-q))

private def rightError (a c : S5) : S5 ≃ S5 where
  toFun := fun b => error a b c
  invFun := fun s => s⁻¹*a⁻¹*c
  left_inv := by intro b; simp [error,mul_assoc]
  right_inv := by intro s; simp [error,mul_assoc]

theorem active_block (f : S5 → ℝ) (x y : X) (a c : S5) :
    (∑ b : S5, if b⁻¹ • x = y then lawRow f a b c else 0) =
      channel f x (a⁻¹ • c • y) - (if a⁻¹ • c • y = x then 1 else 0) := by
  have hp : (∑ b : S5, if b⁻¹ • x = y then prior f (error a b c) else 0) =
      channel f x (a⁻¹ • c • y) := by
    apply Fintype.sum_equiv (rightError a c)
    intro b
    change _ = if error a b c • x = a⁻¹ • c • y then prior f (error a b c) else 0
    have hi : error a b c • x = a⁻¹ • c • y ↔ b⁻¹ • x = y := by
      rw [error, mul_smul,← mul_smul a⁻¹ c y]
      exact (MulAction.injective (a⁻¹*c)).eq_iff
    simp only [hi]
  have hh (b : S5) : (if b⁻¹ • x = y then lawRow f a b c else 0) =
      (if b⁻¹ • x = y then prior f (error a b c) else 0) -
      (if b = a⁻¹*c then (if a⁻¹ • c • y = x then 1 else 0) else 0) := by
    by_cases h : b = a⁻¹*c
    · subst b
      have hi : (a⁻¹*c)⁻¹ • x = y ↔ a⁻¹ • c • y = x := by
        rw [inv_smul_eq_iff,mul_smul]
        exact eq_comm
      simp only [hi,lawRow,mul_inv_cancel_left,if_true]
      split_ifs <;> simp
    · have hu : a*b ≠ c := fun he => h (by rw [← he,inv_mul_cancel_left])
      simp [h,lawRow,hu]
  simp only [hh,Finset.sum_sub_distrib,hp,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem acted_mass (f : S5 → ℝ) (x : X) (k q : ℝ) (i : X × X) (a b : S5) :
    (acted x k q i).mass f a b = channel f (b • i.2) (a⁻¹ • i.1) := by
  unfold Cell.mass acted grid channel
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  simp only [mul_smul]
  rw [smul_eq_iff_eq_inv_smul]

theorem Profile.moment (h : Profile x f q u) (i : X × X) (k : ℝ) (c : S5) :
    (acted x k q i).moment f c =
      if c • i.2 = i.1 then -(120*q*u) else 120*q*(q*u/(1-q)) := by
  let t := c • i.2
  have he (a : S5) :
      (∑ b, if (acted x k q i).A a ∧ (acted x k q i).B b then lawRow f a b c else 0) =
      if a • x = i.1 then channel f x (a⁻¹ • t) - (if a⁻¹ • t = x then 1 else 0) else 0 := by
    by_cases ha : a • x = i.1
    · simp only [acted,grid,ha,true_and,if_true]
      exact active_block _ _ _ _ _
    · simp [acted,grid,ha]
  unfold Cell.moment
  simp_rw [he]
  by_cases hx : c • i.2 = i.1
  · rw [if_pos hx]
    have ht := h.count x i.1
    unfold freq at ht
    rw [← ht,Finset.sum_mul,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a • x = i.1
    · have hm : a⁻¹ • t = x := inv_smul_eq_iff.mpr (hx.trans ha.symm)
      simp [ha,hm,h.center]
    · simp [ha]
  · rw [if_neg hx,← h.averaged i.1 t hx]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a • x = i.1
    · have hm : a⁻¹ • t ≠ x := fun hh => hx ((inv_smul_eq_iff.mp hh).trans ha)
      simp [ha,hm]
    · simp [ha]

theorem Profile.tests (h : Profile x f q u) {i : X × X}
    (hg : (acted x k q i).Good) (hu : 0 < u)
    (hr : q^2*Real.sqrt (2/(q*(1-q)))*u = 240*r) :
    (acted x k q i).Tests f r u := by
  have hq : 0 < q := hg.1
  have hq' : q < 1 := hg.2.1
  let L := Real.sqrt (2/(q*(1-q)))
  have hl : L^2 = 2/(q*(1-q)) := Real.sq_sqrt
    (div_pos (by norm_num) (mul_pos hq (sub_pos.mpr hq'))).le
  have ht : r * L * (1-q) = q*u/120 := by
    calc
      _ = (q^2*L*u)*L*(1-q)/240 := by rw [show q^2*L*u = _ from hr]; ring
      _ = q^2*L^2*u*(1-q)/240 := by ring
      _ = _ := by rw [hl]; field_simp [show 1-q ≠ 0 from (sub_pos.mpr hq').ne']; ring
  refine ⟨⟨hg,h.count x i.1,?_,h.count i.2 i.1⟩,hu,hr,?_,?_,?_⟩
  · refine Eq.trans ?_ (h.count x i.2)
    apply Fintype.sum_equiv (Equiv.inv S5)
    intro b
    simp [acted,grid]
    rfl
  · intro c
    rw [h.moment]
    change _ = -(2*r)*120^2*(L/2*((if c • i.2 = i.1 then (1:ℝ) else 0)-q))
    split
    · linarith only [ht]
    · field_simp [show 1-q ≠ 0 from (sub_pos.mpr hq').ne']
      linarith only [congrArg (fun v : ℝ => v*q) ht]
  · intro a b ha hb
    have ha' : a⁻¹ • i.1 = x := inv_smul_eq_iff.mpr (Eq.symm ha)
    have hb' : b • i.2 = x := (inv_smul_eq_iff.mp hb).symm
    rw [acted_mass,ha',hb']
    exact ⟨by change (a*b) • i.2 = i.1; rw [mul_smul,hb']; exact ha,h.center⟩
  · intro a b htie
    have hh := (acted x k q i).hpos hg
    rw [acted_mass]
    change (¬ (a*b) • i.2 = i.1) ∧ q*u < channel f (b • i.2) (a⁻¹ • i.1)
    rw [mul_smul, show a • b • i.2 = i.1 ↔ i.1 = a • b • i.2 from eq_comm,← inv_smul_eq_iff]
    by_cases ha : (acted x k q i).A a <;> by_cases hb : (acted x k q i).B b
    · exact (htie.symm.not_lt ((acted x k q i).active hg ha hb)).elim
    · have ha' : a⁻¹ • i.1 = x := inv_smul_eq_iff.mpr (Eq.symm ha)
      have hb' : b • i.2 ≠ x := fun he => hb (inv_smul_eq_iff.mpr he.symm)
      rw [ha']
      exact ⟨Ne.symm hb',h.incoming _ hb'⟩
    · have ha' : a⁻¹ • i.1 ≠ x := fun he => ha (inv_smul_eq_iff.mp he).symm
      have hb' : b • i.2 = x := (inv_smul_eq_iff.mp hb).symm
      rw [hb']
      exact ⟨ha',h.outgoing _ ha'⟩
    · simp only [Cell.u,Cell.v,ha,hb,if_false] at htie
      linarith

#print axioms Profile.tests
end
end MAIS.CosetSelection
