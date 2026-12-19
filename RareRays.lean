module

public import PositiveNoise

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace Classical
namespace Dictionary.Rare
variable {t l : ℕ}


/-- The paper's k is l+1. The index zero is none. -/
abbrev Axis (t l : ℕ) := Option (Fin t × Fin l)
abbrev Atom (t l : ℕ) := Axis t l ⊕ Fin t
abbrev Event (t l : ℕ) := Atom t l ⊕ Fin t
abbrev dim (t l : ℕ) := 1+t*l
abbrev width (t l : ℕ) := 1+t*(l+1)
abbrev Space (t l : ℕ) := Ambient (dim t l)
abbrev center : Atom t l := Sum.inl none
abbrev partner (g : Fin t) (j : Fin l) : Atom t l := Sum.inl (some (g,j))
abbrev extra (g : Fin t) : Atom t l := Sum.inr g

def index : Axis t l ≃ Fin (dim t l) := Fintype.equivFinOfCardEq (by
  simp [Axis,dim,Nat.add_comm])
def pos : Atom t l ≃ Fin (width t l) := Fintype.equivFinOfCardEq (by
  unfold Atom Axis width
  rw [Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
  simp only [Fintype.card_fin]
  calc
    t*l+1+t = (t*l+t)+1 :=
      (Nat.add_assoc (t*l) 1 t).trans
        ((congrArg (fun n : ℕ => t*l+n) (Nat.add_comm 1 t)).trans
          (Nat.add_assoc (t*l) t 1).symm)
    _ = 1+t*(l+1) :=
      (Nat.add_comm (t*l+t) 1).trans (congrArg (fun n : ℕ => 1+n) (Nat.mul_succ t l).symm))

def axis (i : Axis t l) : Dir (Space t l) :=
  ⟨EuclideanSpace.single (index i) 1,by simp⟩

theorem basis_inner (i j : Axis t l) :
    ⟪(axis i : Space t l),(axis j : Space t l)⟫ = if i = j then 1 else 0 := by
  change ⟪EuclideanSpace.single (index i) (1:ℝ),EuclideanSpace.single (index j) (1:ℝ)⟫ = _
  simp [EuclideanSpace.inner_single_left,PiLp.single_apply]

def joint (g : Fin t) : Space t l :=
  (axis (none : Axis t l) : Space t l) + ∑ j : Fin l, (axis (some (g,j)) : Space t l)

theorem center_dot (g : Fin t) :
    ⟪(axis (none : Axis t l) : Space t l),joint g⟫ = 1 := by
  simp [joint,inner_add_right,inner_sum,basis_inner]

theorem partner_dot (g h : Fin t) (j : Fin l) :
    ⟪(axis (some (h,j)) : Space t l),joint g⟫ = if h=g then 1 else 0 := by
  by_cases H : h=g
  · subst h
    simp [joint,inner_add_right,inner_sum,basis_inner]
  simp [joint,inner_add_right,inner_sum,basis_inner,H]

theorem joints (g h : Fin t) :
    ⟪joint g,(joint h:Space t l)⟫ = 1+if g=h then (l:ℝ) else 0 := by
  unfold joint at *
  rw [inner_add_left,sum_inner]
  change ⟪(axis (none : Axis t l) : Space t l),joint h⟫ +
    ∑ j : Fin l, ⟪(axis (some (g,j)) : Space t l),joint h⟫ = _
  by_cases H : g=h <;> simp [partner_dot,center_dot,H]

theorem norm_joint (g : Fin t) : ‖(joint g:Space t l)‖ = Real.sqrt (l+1) := by
  rw [← Real.sqrt_sq (norm_nonneg (joint g : Space t l)),← real_inner_self_eq_norm_sq,
    joints,if_pos rfl,add_comm]

def scale (l : ℕ) : ℝ := 1 / Real.sqrt (l+1)
theorem scale_pos (l : ℕ) : 0 < scale l := by unfold scale; positivity
theorem scale_lt (hl : 1 ≤ l) : scale l < 9/10 := by
  have ht : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hs : (10:ℝ)/9 < Real.sqrt ((l:ℝ)+1) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  unfold scale
  rw [div_lt_iff₀ (by positivity)]
  linarith

def ray (g : Fin t) : Dir (Space t l) :=
  ⟨scale l • (joint g : Space t l), by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos l),
      norm_joint,scale,div_mul_cancel₀ _ (by positivity)]⟩

def feature : Atom t l → Dir (Space t l)
  | .inl i => axis i
  | .inr g => ray g

def truth (t l : ℕ) : Dict (Space t l) (width t l) := feature ∘ pos.symm

theorem at_pos (i : Atom t l) : truth t l (pos i) = feature i := by
  simp [truth]

theorem max_align (g : Fin t) :
    ⟪(feature (center : Atom t l) : Space t l), (feature (extra g : Atom t l) : Space t l)⟫ = scale l := by
  change ⟪(axis (none : Axis t l) : Space t l),scale l • joint g⟫ = _
  rw [real_inner_smul_right,center_dot,mul_one]

theorem axis_align (i : Axis t l) (g : Fin t) :
    |⟪(axis i : Space t l),(ray (l:=l) g : Space t l)⟫| ≤ scale l := by
  change |⟪(axis i : Space t l),scale l • joint g⟫| ≤ scale l
  rw [real_inner_smul_right]
  rcases i with _|⟨h,j⟩
  · rw [center_dot,mul_one,abs_of_pos (scale_pos _)]
  rw [partner_dot]
  split
  · rw [mul_one,abs_of_pos (scale_pos _)]
  rw [mul_zero,abs_zero]
  exact (scale_pos _).le

theorem coherence (hl : 1 ≤ l) (i j : Atom t l) (hne : i ≠ j) :
    |⟪(feature i:Space t l),(feature j:Space t l)⟫| ≤ scale l := by
  rcases i with i|g <;> rcases j with j|h
  · rw [feature,feature,basis_inner,if_neg (fun e => hne (congrArg Sum.inl e)),abs_zero]
    exact (scale_pos _).le
  · exact axis_align i h
  · rw [real_inner_comm]
    exact axis_align j g
  change |⟪scale l • joint g,scale l • (joint h:Space t l)⟫| ≤ _
  rw [real_inner_smul_left,real_inner_smul_right,joints,
    if_neg (fun e => hne (congrArg Sum.inr e)),add_zero,mul_one,abs_of_pos (mul_pos (scale_pos l) (scale_pos l))]
  nlinarith [scale_lt hl,scale_pos l]

theorem feature_inj (hl : 1 ≤ l) : Function.Injective (feature (t:=t) (l:=l)) := by
  intro i j h
  by_contra hn
  have hc := coherence hl i j hn
  rw [h,real_inner_self_eq_norm_sq,unit_norm,one_pow,abs_one] at hc
  linarith [scale_lt hl]

#print axioms coherence
end Dictionary.Rare
