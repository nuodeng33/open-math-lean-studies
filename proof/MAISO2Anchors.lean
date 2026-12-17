module

public import MAISO2FourProfiles

@[expose] public section

/-! Identification modulus. Exact centering belongs to the real simplex.
Only rational queries are used against a policy. -/
open Set
open scoped BigOperators Classical
namespace MAIS.O2.Example
noncomputable section

def mass (x y : ℝ) := 1/10 - (2/5)*(x+y-1)
def formula (θ u : ℝ) := (4/5)*(2*θ-1) + 2*u - 1/5

theorem mass_allowed {x y : ℝ} (hx : x ∈ window) (hy : y ∈ window) :
    mass x y ∈ Icc (0:ℝ) (1/5) := by
  unfold mass
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

def anchor (u : ℚ) (hu : u ∈ Icc (0:ℚ) (1/5)) : Query :=
  ⟨![4/5,1/5-u,u,0], by
    constructor
    · intro j
      fin_cases j <;> norm_num <;> linarith [hu.1,hu.2]
    · simp [Fin.sum_univ_succ]; ring⟩

theorem anchor_eq (θ : ℝ) (u : ℚ) (hu : u ∈ Icc (0:ℚ) (1/5)) :
    gap θ (anchor u hu) = formula θ u := by
  rw [gap_eq]
  change (((4/5:ℚ):ℝ) - ((0:ℚ):ℝ)) * (2*θ-1) + ((u:ℝ) - ((1/5-u:ℚ):ℝ)) = _
  norm_num [formula]
  ring

def anchorLoss (x y u p : ℝ) :=
  max (scalarRegret (formula x u) p) (scalarRegret (formula y u) p)

theorem loss_drift {x y u p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hu : mass x y ≤ u) :
    2*(y-x)/5 - (u-mass x y) ≤ anchorLoss x y u p := by
  have hm : 0 ≤ (1-p)*(u-mass x y) :=
    mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hu)
  have hl := le_max_left (scalarRegret (formula x u) p) (scalarRegret (formula y u) p)
  have hr := le_max_right (scalarRegret (formula x u) p) (scalarRegret (formula y u) p)
  have ha := le_max_left 0 (formula x u)
  have hb := le_max_right 0 (formula y u)
  unfold anchorLoss
  unfold scalarRegret at hl hr ⊢
  unfold formula at hl hr ha hb ⊢
  unfold mass at hm ⊢
  linarith

theorem centered_minimum {x y : ℝ} (hxy : x ≤ y) :
    IsLeast {r | ∃ p ∈ Icc (0:ℝ) 1, anchorLoss x y (mass x y) p = r} (2*(y-x)/5) := by
  have hx : formula x (mass x y) ≤ 0 := by unfold formula mass; linarith
  have hy : 0 ≤ formula y (mass x y) := by unfold formula mass; linarith
  constructor
  · refine ⟨1/2,by norm_num,?_⟩
    rw [anchorLoss,scalarRegret,scalarRegret,max_eq_left hx,max_eq_right hy]
    unfold formula mass
    rw [show 0 - 1/2*(4/5*(2*x-1)+2*(1/10-2/5*(x+y-1))-1/5) = 2*(y-x)/5 by ring]
    exact max_eq_left (by linarith)
  · rintro _ ⟨p,hp,rfl⟩
    simpa using loss_drift (x:=x) (y:=y) hp le_rfl

theorem approx_right {a ε : ℝ} (ha : a ∈ Icc (0:ℝ) (1/5)) (he : 0 < ε) :
    ∃ u ∈ Icc (0:ℚ) (1/5), a ≤ (u:ℝ) ∧ (u:ℝ) < a+ε := by
  rcases eq_or_lt_of_le ha.2 with ha'|ha'
  · exact ⟨1/5,by norm_num,by norm_num [ha'],by norm_num [ha']; exact he⟩
  obtain ⟨u,hl,hr⟩ := exists_rat_btwn (lt_min ha' (lt_add_of_pos_right a he))
  have h₀ := ha.1.trans hl.le
  have h₁ := (lt_min_iff.mp hr).1.le
  refine ⟨u,⟨?_,?_⟩,hl.le,(lt_min_iff.mp hr).2⟩
  · exact_mod_cast h₀
  · exact (Rat.cast_le (K:=ℝ)).mp (by simpa using h₁)

theorem identified_order {x y δ : ℝ} {π : Policy} (hx : x ∈ identified δ π)
    (hy : y ∈ identified δ π) : 2*(y-x)/5 ≤ δ := by
  by_contra! h
  obtain ⟨u,hu,hl,hr⟩ := approx_right (mass_allowed hx.1 hy.1) (sub_pos.mpr h)
  let q := anchor u hu
  have h₀ := hx.2 q
  have h₁ := hy.2 q
  rw [regret_eq,show gap x q = _ from anchor_eq x u hu] at h₀
  rw [regret_eq,show gap y q = _ from anchor_eq y u hu] at h₁
  have hh := (loss_drift (π q).property hl).trans (max_le h₀ h₁)
  linarith

theorem identification_modulus {x y δ : ℝ} {π : Policy} (hx : x ∈ identified δ π)
    (hy : y ∈ identified δ π) : 2*|x-y|/5 ≤ δ := by
  rcases le_total y x with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact identified_order hy hx
  · rw [abs_of_nonpos (sub_nonpos.mpr he),neg_sub]
    exact identified_order hx hy

#print axioms centered_minimum
#print axioms identification_modulus

end
end MAIS.O2.Example
