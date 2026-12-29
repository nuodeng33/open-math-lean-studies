module

public import RankCompetition.TR05.JetCircuitLocal

/-!
Intersect all receiver tests on the original common family of coefficient matrices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

variable [Fintype A] [Fintype B]
namespace Layout

def Play (f : (I → Seed A B) → A → ℝ) (g : (I → Seed A B) → B → ℝ) :=
  PMap (fun z => outer (f z) (g z))

theorem play {f : (I → Seed A B) → A → ℝ} {g : (I → Seed A B) → B → ℝ}
    (hf : ∀ a, IsPoly (fun z => f z a)) (hg : ∀ b, IsPoly (fun z => g z b)) :
    Play f g :=
  poly_pi fun p => (hf p.1).mul (hg p.2)

variable (L : Layout I) (j : I)

theorem all_firm (z : I → Seed A B) : L.Seen z j (firm (fun t => L.least t j) z) := by
  have hx (i : I) (k) (a) : IsPoly (fun y : I → Seed A B => dx (y i) k a) :=
    IsPoly.linear (⟨⟨fun y => dx (y i) k a,fun u v => by simp [dx]⟩,
      fun c u => by simp [dx]⟩ : (I → Seed A B) →ₗ[ℝ] ℝ)
  have hy (i : I) (k) (b) : IsPoly (fun y : I → Seed A B => dy (y i) k b) :=
    IsPoly.linear (⟨⟨fun y => dy (y i) k b,fun u v => by simp [dy]⟩,
      fun c u => by simp [dy]⟩ : (I → Seed A B) →ₗ[ℝ] ℝ)
  have ha (i : I) (a) : IsPoly (fun y : I → Seed A B => (y i).2.1 a) :=
    IsPoly.linear (⟨⟨fun y => (y i).2.1 a,fun _ _ => rfl⟩,fun _ _ => rfl⟩ :
      (I → Seed A B) →ₗ[ℝ] ℝ)
  have hb (i : I) (b) : IsPoly (fun y : I → Seed A B => (y i).2.2 b) :=
    IsPoly.linear (⟨⟨fun y => (y i).2.2 b,fun _ _ => rfl⟩,fun _ _ => rfl⟩ :
      (I → Seed A B) →ₗ[ℝ] ℝ)
  constructor
  · intro i k hk
    refine ⟨fun t => line (t i) k,?_,rfl,fun t => (L.smallest t j).radial _ _ hk⟩
    simp_rw [convolution]
    exact PMap.sum _ (z:=fun l y => outer (dx (y i) l) (dy (y i) (k-l)))
      (fun l _ => play (hx _ _) (hy _ _))
  · exact fun i h => ⟨fun y => atom (y i),play (ha i) (hb i),rfl,fun y => (L.smallest y j).simple _ h⟩
  · exact fun k h v => ⟨fun y => outer (dx (y j) k) v,play (hx j k) (fun _ => .const _),rfl,
      fun y => (L.smallest y j).hereX _ h v⟩
  · exact fun k h u => ⟨fun y => outer u (dy (y j) k),play (fun _ => .const _) (hy j k),rfl,
      fun y => (L.smallest y j).hereY _ h u⟩
  · exact fun h v => ⟨fun y => outer (y j).2.1 v,play (ha j) (fun _ => .const _),rfl,
      fun y => (L.smallest y j).endX h v⟩
  · exact fun h u => ⟨fun y => outer u (y j).2.2,play (fun _ => .const _) (hb j),rfl,
      fun y => (L.smallest y j).endY h u⟩
  · intro i h k l hk hl
    refine ⟨fun y => shift (y i) k l,?_,rfl,fun y => (L.smallest y j).core _ h _ _ hk hl⟩
    exact PMap.sub (play (hx i _) (hy i _)) (play (hx i _) (hy i _))
  · exact fun i he ht k hk => ⟨fun y => outer (dx (y i) k) (y i).2.2,play (hx i _) (hb i),
      rfl,fun y => (L.smallest y j).sendX _ he ht _ hk⟩
  exact fun i he ht k hk => ⟨fun y => outer (y i).2.1 (dy (y i) k),play (ha i) (hy i k),
    rfl,fun y => (L.smallest y j).sendY _ he ht _ hk⟩

theorem simultaneous [Fintype I] {a b : ℕ} (H : L.Valid a b r)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    ∃ z : I → Seed (Fin a) (Fin b), ∀ j, L.burden a b r j ≤ finrank ℝ (L.least z j) := by
  apply common
  intro j
  obtain ⟨z,hz⟩ := local_stock H ha hb hab j
  exact ⟨z,hz.trans (Submodule.finrank_mono (fun _ h => h _ (L.all_firm j z)))⟩

end Layout

end Circuit

end RankCompetition.TR05.Jet
