module

public import RankCompetition.TR05.TwinOpen
public import RankCompetition.TR05.TwinSchedule

/-!
The homogeneous differential with five normalization equations per
pair. The coefficient variables are independent across all rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

abbrev ArrayData (A B C D : Type) := (D → Node A B) × (D → C → Coeff)
abbrev Target (A B C D : Type) := (C × A × B → ℝ) × (D → Gauge)

def pin (s : Frame A B I) (f : D → I) (w : D → Node A B) (d : D) :=
  s.gauge (f d) (w d)

variable [Fintype D]

def block (s : Frame A B I) (f : D → I) (z : ArrayData A B C D) :
    ArrayData A B C D →ₗ[ℝ] Target A B C D where
  toFun w := (fun p => ∑ d, entry (z.1 d) (w.1 d) (z.2 d p.1) (w.2 d p.1) p.2.1 p.2.2,
    pin s f w.1)
  map_add' w v := by
    apply Prod.ext
    · funext p
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,entry_add,sum_add_distrib]
    rfl
  map_smul' a w := by
    apply Prod.ext
    · funext p
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
        entry_smul,mul_sum]
    rfl

variable [Fintype A] [Fintype B] [Fintype C]

theorem block_poly (s : Frame A B I) (f : D → I) (w : ArrayData A B C D) :
    PMap (fun z => block s f z w) := by
  refine PMap.prod ?_ (PMap.const (pin s f w.1))
  apply poly_pi
  rintro ⟨c,x,y⟩
  refine IsPoly.sum univ (z:=fun d (z : ArrayData A B C D) =>
    entry (z.1 d) (w.1 d) (z.2 d c) (w.2 d c) x y) ?_
  intro d _
  have h₁ : PMap (fun z : ArrayData A B C D => z.1 d) :=
    (PMap.linear (show (D → Node A B) →ₗ[ℝ] Node A B from LinearMap.proj d)).comp PMap.fst
  have h₂ : PMap (fun z : ArrayData A B C D => z.2 d c) :=
    (PMap.linear (show (C → Coeff) →ₗ[ℝ] Coeff from LinearMap.proj c)).comp
      ((PMap.linear (show (D → C → Coeff) →ₗ[ℝ] (C → Coeff) from LinearMap.proj d)).comp PMap.snd)
  exact entry_poly h₁ h₂ _ _ _ _

end RankCompetition.TR05.Twin
