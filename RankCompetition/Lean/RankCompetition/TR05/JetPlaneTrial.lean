module

public import RankCompetition.TR05.JetPlaneCore
public import RankCompetition.TR05.JetPlaneExterior

/-!
Each external label is read in its own positions. Removing them leaves the injective active system.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Plane
open RankCompetition.TR05.Group
variable {A B C I L J D : Type}

namespace Coordinates
variable (G : Coordinates A B I) {P : Type} [Fintype I] [Fintype L]
    (e : P × Bool ↪ I)

theorem block_zero (z : G.Avail P) (v : I → Point A B) (w : I → Bool → ℝ)
    (u : Bool → ℝ)
    (he : ∀ k d, G.inside v w k (G.tag e z d).1 (G.tag e z d).2 + u k = 0) :
    u = 0 := by
  have aux (i : P) (y : Bool → ℝ) (h : ∀ k d, G.coeff (e (i,d)) k * y d + u k = 0) :
      u = 0 := by
    have ht := G.slopes (i:=e (i,false)) (j:=e (i,true))
      (e.injective.ne (by simp)) (u:=y false) (v:=-y true) (by
        intro k;linarith [h k false,h k true])
    exact funext fun k => by simpa [ht.1] using h k false
  rcases z with ⟨a,b⟩|⟨i,b⟩|⟨a,i⟩
  · funext k
    simpa only [tag,G.blank v w k a.property b.property,zero_add,Pi.zero_apply] using (he k false)
  · apply aux i (fun d => (v (e (i,d))).2 b.val)
    intro k d
    simpa only [tag,G.strip_x v w _ _ b.property] using he k d
  apply aux i (fun d => (v (e (i,d))).1 a.val)
  intro k d
  simpa only [tag,G.strip_y v w _ _ a.property] using he k d

def trial (o : I ⊕ L ≃ D) (g : L ↪ G.Avail P) (d : D) :=
  Sum.elim G.center (G.offer e ∘ g) (o.symm d)

theorem trial_full (o : I ⊕ L ≃ D) (g : L ↪ G.Avail P) :
    Function.Injective (G.test o (G.trial e o g)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨v,w,u⟩ hz
  have hg (i : I) : G.pivots i (v i) = 0 := congrFun (congrArg Prod.snd hz) i
  have he (k : Bool) (a : A) (b : B) : G.inside v w k a b +
      ∑ l, u l k * value (G.offer e (g l)) a b = 0 := by
    have hh := congrFun (congrArg Prod.fst hz) (k,a,b)
    simpa only [test,LinearMap.coe_mk,AddHom.coe_mk,trial,o.symm_apply_apply,Sum.elim_inl,
      Sum.elim_inr,Function.comp_apply,inside,Prod.fst_zero,Pi.zero_apply] using hh
  have hu : u = 0 := by
    funext l
    refine G.block_zero e (g l) v w (u l) ?_
    intro k d
    simpa [G.read_offer,mul_ite] using he k (G.tag e (g l) d).1 (G.tag e (g l) d).2
  obtain ⟨hv,hw⟩ := G.recover v w hg (fun k a b => by simpa [hu] using he k a b)
  exact Prod.ext hv (Prod.ext hw hu)

end Coordinates

end Plane

end RankCompetition.TR05.Jet
