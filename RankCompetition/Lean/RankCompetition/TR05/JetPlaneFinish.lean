module

public import RankCompetition.TR05.JetPlaneRecover
public import RankCompetition.TR05.JetPlaneSize
public import RankCompetition.TR05.JetCenter

/-!
An ordinary rank bound in any three remaining factors by grouping the coefficient coordinates into pairs.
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

open RankCompetition.TR05.Group.Block RankCompetition.TR05.Group.Growth
open RankCompetition.TR05.Confluence
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

theorem ordinary_from_raw (p : Full n) (x : Fin r → Raw n S) (hx : ∀ i, Nonvanishing (x i))
    (hi : Function.Injective (assemble (reduced p) x)) :
    Ordinary (chart p S) r := by
  refine ⟨fun i => Growth.point p (x i),?_⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro u hu
  let w (i : Fin r) := Growth.motion p (x i) (u i).1 (u i).2
  have he : assemble (reduced p) x w = 0 := by
    rw [assemble_apply]
    simp only [w,motion_apply p (hx _)]
    exact hu
  have hw : w = 0 := hi (he.trans (map_zero _).symm)
  funext i
  obtain ⟨h₁,h₂⟩ := motion_kernel p (hx i) _ _ (congrFun hw i)
  exact Prod.ext h₁ h₂

theorem Three.full (T : Three S) (p : Full n) (G : T.Picks n I)
    (f : Fin r → I) (h : General (fun z : T.Data3 n r => Function.Injective (block G f z))) :
    Ordinary (chart p S) r := by
  obtain ⟨x,hx,hi⟩ := (general_nonzero.and
    (h.lift (PMap.linear T.order) T.order_onto)).some
  exact ordinary_from_raw p x hx (T.reduced_inj p G f x hx hi)

theorem Three.fit (T : Three S) (p : Full n) {t m : ℕ} (hm : 0 < m)
    (hc : 2*m ≤ n T.z) (ha : t ≤ n T.x) (hb : t ≤ n T.y)
    (ht : t ≤ r) (hr : r ≤ m*t)
    (hs : r - t ≤ (n T.x-t)*(n T.y-t) + t / 2 * ((n T.x-t)+(n T.y-t))) :
    Ordinary (chart p S) r := by
  obtain ⟨G⟩ := choose_coordinates ha hb
  obtain ⟨P⟩ := Twin.plan hm hc ht hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (t/2) × Bool) ≤ Fintype.card (Fin t) by
      simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];omega)
  obtain ⟨g⟩ := available (L:=Fin (r-t)) G (Fin (t/2)) (by simpa only [Fintype.card_fin])
  exact T.full p G P.slot (Schedule.generic_block G P e g)

end Plane

end RankCompetition.TR05.Jet
