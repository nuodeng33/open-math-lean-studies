module

public import LogRank.InteriorPotential

/-! Both endpoint tests hold on an explicit interval whose
length depends only on the real rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

variable {a : X → Vec r} {v : Y → Vec r}

theorem chord_center (x x' : X) (a : X → Vec r) (z : ℝ) :
    half (center (chord z x x') a) = bar z (half (a x)) (half (a x')) := by
  ext j
  simp only [half,center,avg_chord,bar]
  ring

theorem point_center (x : X) (a : X → Vec r) : center (point x) a = a x :=
  funext fun _ => avg_point _ _

theorem row_inside (ha : ∀ x, unit (a x)) (hv : ∀ y, v y ∈ polar a)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (x x' y) :
    rowGap (inside a v) z x x' y ≤ 192*z*scale r := by
  have hh (i) : Good (polar a) (a i) := ⟨ha _,fun _ h => h.2 i⟩
  have hu := row_lipschitz (hh x) (hh x') (half_polar (hv y)) (half_unit (hv y).1) hz
  simp only [rowGap,inside,point_center,chord_center]
  linarith only [hu]

theorem col_inside (ha : ∀ x, unit (a x)) (hv : ∀ y, v y ∈ polar a)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (x y y') :
    colGap (inside a v) z x y y' ≤ 192*z*scale r := by
  have hh (i) : Good (polar a) (a i) := ⟨ha _,fun _ h => h.2 i⟩
  have hu := col_lipschitz (half_good (hh x)) (hv y) (hv y') hz
  simp only [colGap,inside,point_center,chord_center]
  linarith only [hu]

def step (r : ℕ) := 1/(1536*scale r)

theorem scale_pos (r : ℕ) : 1 ≤ scale r := by
  have h : 1 ≤ (height r : ℝ) := by exact_mod_cast height_pos r
  exact one_le_pow₀ h

theorem step_range (r : ℕ) : 0 < step r ∧ step r ≤ 1/16 := by
  have hh := scale_pos r
  unfold step
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem endpoint_bound (hz : z ≤ step r) : 192*z*scale r ≤ 1/8 := by
  have hh := scale_pos r
  rw [step,le_div_iff₀ (by positivity)] at hz
  linarith only [hz]

theorem interior (f : X → Y → Bool) (b : Bool) :
    let F := colorMatrix f b
    ∃ T, Controls F (64*scale F.rank) T ∧ Invariant F T ∧
      ∀ z, 0 < z → z ≤ step F.rank → Test f b z T := by
  let F := colorMatrix f b
  have hf (x y) : |F x y| ≤ 1 := by
    dsimp [F,colorMatrix]
    split <;> norm_num
  obtain ⟨a,v,ha,hv,he⟩ := factor hf
  have hu (y) : v y ∈ polar a := ⟨hv y,fun x => (he x y).symm ▸ hf x y⟩
  have hc := inside_controls ha hu he
  refine ⟨inside a v,hc,inside_invariant he,fun z hz hs => ?_⟩
  have hh := hs.trans (step_range _).2
  have ht : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.le,by linarith⟩
  exact ⟨hz,by linarith,by_controls hc ht,
    fun x x' y _ _ => (row_inside ha hu ht x x' y).trans (endpoint_bound hs),
    fun x y y' _ _ => (col_inside ha hu ht x y y').trans (endpoint_bound hs)⟩

end LogRank.Corners
