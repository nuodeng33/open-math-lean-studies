module

public import RankCompetition.TR05.TwinRuling
public import RankCompetition.TR05.TwinRecover
public import RankCompetition.TR05.TwinEmpty

/-!
The test on one coefficient plane. The active positions have
all angular variables, the others have the two coefficient
columns only. Five linear normalization conditions are retained
at every active position.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

abbrev PlaneData (A B I L : Type) :=
  (I → Node A B) × (I → Bool → Coeff) × (L → Bool → Coeff)

namespace Frame
variable [Fintype I] [Fintype L] (s : Frame A B I) (e : I ⊕ L ≃ D)

def plane (z : D → Node A B) :
    PlaneData A B I L →ₗ[ℝ] (Bool × A × B → ℝ) × (I → Gauge) where
  toFun w :=
    (fun b => (∑ i, entry (z (e (.inl i))) (w.1 i) (rise (s.w i) b.1)
        (w.2.1 i b.1) b.2.1 b.2.2) +
      ∑ l, radial (z (e (.inr l))) (w.2.2 l b.1) b.2.1 b.2.2,
      fun i => s.gauge i (w.1 i))
  map_add' w v := by
    apply Prod.ext
    · funext b
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,entry_add,sum_add_distrib]
      simp [radial,add_mul,add_add_add_comm,sum_add_distrib]
    funext i; rfl
  map_smul' c w := by
    apply Prod.ext
    · funext b
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,entry_smul,
        RingHom.id_apply]
      simp [radial,mul_sum,mul_add,mul_assoc]
    funext i; rfl

variable [Fintype A] [Fintype B]

def place (T : Tile L s.region) (d : D) : Node A B :=
  Sum.elim s.node T.data (e.symm d)

theorem trial (T : Tile L s.region) : Function.Injective (s.plane e (s.place e T)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨v,u,w⟩ he
  have hg (i) : s.gauge i (v i) = 0 := congrFun (congrArg Prod.snd he) i
  have hp (x : A) (y : B) (b : Bool) :
      s.total v u x y b + ∑ l, radial (T.data l) (w l b) x y = 0 := by
    have hc := congrFun (congrArg Prod.fst he) (b,x,y)
    simpa only [plane,LinearMap.coe_mk,AddHom.coe_mk,place,e.symm_apply_apply,
      Sum.elim_inl,Sum.elim_inr,total,Prod.fst_zero,Pi.zero_apply] using hc
  have hs : s.Silent v u := by
    intro x y hh b
    have hx := mt (s.mem_region x y).mp hh
    simpa only [T.off hx,sum_const_zero,add_zero] using hp x y b
  obtain ⟨hv,hu⟩ := s.recover v u hs hg
  subst v;subst u
  refine Prod.ext rfl (Prod.ext rfl ?_)
  have hz (b : Bool) : (fun l => w l b) = 0 := by
    apply T.recover
    intro x y
    simpa [total] using hp x y b
  exact funext fun l => funext fun b => congrFun (hz b) l

end Frame

end RankCompetition.TR05.Twin
