module

public import RankCompetition.NR01.TransferPair
public import Mathlib.Analysis.Normed.Group.Bounded

/-! A single bound for every polynomial coefficient of the vector field.
The moment disks reduce the proof to compactness. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Set

namespace RankCompetition.NR01.Transfer

open RankCompetition.NR01.Flux

abbrev Four := Pt × Pt

def coeffX (p : Four) : ℝ :=
  18*p.1.1 + f1 p.1.1 p.1.2 +
    (g1 p.1.1 p.1.2 * p.2.2 + g2 p.1.1 p.1.2 * (-d p.1.1 p.1.2 - p.2.1))

def coeffT (p : Four) : ℝ :=
  18*p.1.2 + f2 p.1.1 p.1.2 -
    (g1 p.1.1 p.1.2 * p.2.1 + g2 p.1.1 p.1.2 * (p.2.2 - p.1.1))

def mixedX (p : Four) : ℝ := (-1)*(p.1.1*p.2.2+p.2.1*p.1.2)
def mixedT (p : Four) : ℝ := 1 + p.1.1*p.2.1 - p.1.2*p.2.2

def box4 := Icc (((-20,-20),(-20,-20)) : Four) ((20,20),(20,20))

lemma coeffX_cont : Continuous coeffX := by
  unfold coeffX d
  have hf : Continuous (fun p : Four => f1 p.1.1 p.1.2) :=
    Wave.regular_f1.continuous.comp continuous_fst
  have hg : Continuous (fun p : Four => g1 p.1.1 p.1.2) :=
    Wave.regular_g1.continuous.comp continuous_fst
  have hk : Continuous (fun p : Four => g2 p.1.1 p.1.2) :=
    Wave.regular_g2.continuous.comp continuous_fst
  exact ((continuous_const.mul continuous_fst.fst).add hf).add
    ((hg.mul continuous_snd.snd).add (hk.mul (by fun_prop)))

lemma coeffT_cont : Continuous coeffT := by
  unfold coeffT
  have hf : Continuous (fun p : Four => f2 p.1.1 p.1.2) :=
    Wave.regular_f2.continuous.comp continuous_fst
  have hg : Continuous (fun p : Four => g1 p.1.1 p.1.2) :=
    Wave.regular_g1.continuous.comp continuous_fst
  have hk : Continuous (fun p : Four => g2 p.1.1 p.1.2) :=
    Wave.regular_g2.continuous.comp continuous_fst
  exact ((continuous_const.mul continuous_fst.snd).add hf).sub
    ((hg.mul continuous_snd.fst).add (hk.mul (continuous_snd.snd.sub continuous_fst.fst)))

lemma moments_bound {u v α β : ℝ}
    (hd : u^2 + v^2 + v ≤ 2)
    (he : (α-a0 u v)^2+(β-b0 u v)^2 ≤ radius u v ^ 2) :
    ((u,v),(α,β)) ∈ box4 := by
  have hu : -2 ≤ u ∧ u ≤ 2 := by
    constructor <;> nlinarith only [hd,sq_nonneg (v+1/2)]
  have hv : -2 ≤ v ∧ v ≤ 1 := by
    constructor <;> nlinarith only [hd,sq_nonneg u]
  have hR : 0 ≤ radius u v := by unfold radius; linarith
  have ha : -(radius u v) ≤ α-a0 u v ∧ α-a0 u v ≤ radius u v := by
    constructor <;> nlinarith only [hR,he,sq_nonneg (β-b0 u v)]
  have hb : -(radius u v) ≤ β-b0 u v ∧ β-b0 u v ≤ radius u v := by
    constructor <;> nlinarith only [hR,he,sq_nonneg (α-a0 u v)]
  have hx : -20 ≤ α ∧ α ≤ 20 := by
    unfold a0 radius at ha
    constructor <;> nlinarith [sq_nonneg u,sq_nonneg v]
  have hy : -20 ≤ β ∧ β ≤ 20 := by
    unfold b0 radius at hb
    constructor <;> nlinarith [sq_nonneg (u+v),sq_nonneg (u-v),sq_nonneg u,sq_nonneg v]
  exact ⟨⟨⟨by linarith, by linarith⟩,hx.1,hy.1⟩,⟨by linarith, by linarith⟩,hx.2,hy.2⟩

lemma uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ box4,
      |coeffX p| ≤ K ∧ |coeffT p| ≤ K ∧ |mixedX p| ≤ K ∧ |mixedT p| ≤ K := by
  let f := fun p => |coeffX p| + |coeffT p| + |mixedX p| + |mixedT p|
  have h : Continuous f := by
    have hx : Continuous mixedX := by unfold mixedX; fun_prop
    have ht : Continuous mixedT := by unfold mixedT; fun_prop
    exact ((coeffX_cont.abs.add coeffT_cont.abs).add hx.abs).add ht.abs
  have hs : IsCompact box4 := isCompact_Icc
  obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn h.continuousOn
  refine ⟨|M|+1, by positivity,fun p hp => ?_⟩
  have hu := (le_abs_self (f p)).trans (show |f p| ≤ M from hm p hp)
  unfold f at hu
  have hm' := le_abs_self M
  have h₁ := abs_nonneg (coeffX p)
  have h₂ := abs_nonneg (coeffT p)
  have h₃ := abs_nonneg (mixedX p)
  have h₄ := abs_nonneg (mixedT p)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

namespace Wave

variable {w b : Wave} {z : Pt}

def params (w : Wave) (z : Pt) : Four := ((w.u z,w.v z),(w.α z,w.β z))

lemma Solves.in_box (h : w.Solves z) : w.params z ∈ box4 :=
  moments_bound h.disks.1 h.disks.2

lemma mixed_box (h : w.Solves z) (k : b.Solves z) :
    ((w.u z,w.v z),(b.u z,b.v z)) ∈ box4 :=
  ⟨⟨h.in_box.1.1,k.in_box.1.1⟩,h.in_box.2.1,k.in_box.2.1⟩

lemma Solves.lx_eq (h : w.Solves z) : w.lx z = coeffX (w.params z) := by
  unfold lx
  rw [h.angle.dt,h.tilt.dt]
  rfl

lemma Solves.lt_eq (h : w.Solves z) : w.lt z = coeffT (w.params z) := by
  unfold lt
  rw [h.angle.dx,h.tilt.dx]
  rfl

end Wave

end RankCompetition.NR01.Transfer
