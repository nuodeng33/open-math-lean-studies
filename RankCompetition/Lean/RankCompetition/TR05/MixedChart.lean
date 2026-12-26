module

public import RankCompetition.TR05.MixedReduce
public import RankCompetition.TR05.Confluent

/-!
Exact logarithmic formula for the polar of a squarefree monomial.
The diagonal subtraction records the missing repeated indices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group.Mixed

open RankCompetition.TR05.Group.Growth RankCompetition.TR05.Group.Block
variable {d k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

open Chart RankCompetition.TR05.Confluence

theorem polar_log {K : Type} (s : Finset K) (x u w : Pt K) (hx : ∀ i, x i ≠ 0) :
    dd s x (fun i => x i * u i) w =
      m s x * ((∑ i ∈ s, u i) * (∑ i ∈ s, w i / x i) -
        ∑ i ∈ s, u i * (w i / x i)) := by
  rw [sum_mul,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : d (s.erase i) x w =
      m (s.erase i) x * ∑ j ∈ s.erase i, w j / x j := by
    simpa using Radix.log_line (s.erase i) x w hx 0
  rw [he,← mul_sub,← sum_erase_eq_sub hi]
  unfold m
  rw [← prod_erase_mul _ _ hi]
  ring

variable (p : Full n)

def place (z : Input n S) : Pt (Coord p S) × Pt (Coord p S) :=
  (point p z.1,fun i => point p z.1 i * centered p z.2 i)

def convertData (z : Input n S) (u : Core p S) : Core p S :=
  let w (i) := u.2 i / point p z.1 i
  (prodCell z.1 (origin p S))⁻¹ •
    ((u.1.1,fun i => u.1.2 i / point p z.1 i -
      (centered p z.2 i + ell z.2 (origin p S)) * w i),w)

def actual (C : Chart (Coord p S) (Cell n S)) (x : Pt (Coord p S) × Pt (Coord p S))
    (u : Core p S) := doublet C x (u.1,0,u.2)

theorem convert_kernel {z : Input n S} (hz : Nonvanishing z.1) (u : Core p S)
    (h : convertData p z u = 0) : u = 0 := by
  obtain he := (smul_eq_zero.mp h).resolve_left (inv_ne_zero (prod_nonzero hz (origin p S)))
  have hw : u.2 = 0 := by
    ext i
    have hi : u.2 i / point p z.1 i = 0 := congrFun (congrArg Prod.snd he) i
    exact (div_eq_zero_iff.mp hi).resolve_right (point_nonzero p hz i)
  refine Prod.ext (Prod.ext (congrArg (fun v => v.1.1) he) ?_) hw
  ext i
  have hi := congrFun (congrArg (fun v => v.1.2) he) i
  have ht : u.1.2 i / point p z.1 i = 0 := by simpa only [hw,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,zero_div,
    mul_zero,sub_zero] using hi
  exact (div_eq_zero_iff.mp ht).resolve_right (point_nonzero p hz i)

theorem convert_apply {z : Input n S} (hz : Nonvanishing z.1) (u : Core p S) :
    model p z (convertData p z u) = actual p (chart p S) (place p z) u := by
  ext q
  let x := point p z.1
  let w (i) := u.2 i / x i
  let e := ell z.2 (origin p S)
  have f : (∑ i ∈ mask p S q, (centered p z.2 i + e) * w i) =
      (∑ i ∈ mask p S q, centered p z.2 i * w i) + e * ∑ i ∈ mask p S q, w i := by
    simp only [add_mul,sum_add_distrib,mul_sum]
  have m' : m (mask p S q) x = prodCell z.1 q / prodCell z.1 (origin p S) :=
    val_div p hz q
  have hp := polar_log (mask p S q) x (centered p z.2) u.2 (point_nonzero p hz)
  have hd := Radix.log_line (mask p S q) x u.1.2 (point_nonzero p hz) u.1.1
  rw [convertData,map_smul,Pi.smul_apply,smul_eq_mul,formula]
  change _ = u.1.1 * m (mask p S q) x + Chart.d (mask p S q) x u.1.2 +
    dd (mask p S q) x (fun i => x i * centered p z.2 i) u.2
  rw [hd,hp,m',sum_sub_distrib]
  dsimp only [e,w,x] at f ⊢
  rw [f,centered_sum]
  simp only [div_eq_mul_inv]
  ring

end RankCompetition.TR05.Group.Mixed
