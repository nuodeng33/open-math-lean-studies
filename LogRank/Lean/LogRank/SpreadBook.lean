module

public import LogRank.SpreadFamily

/-! Simultaneous use of two finite menus with a shared compatibility relation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]
open StructureCompetition Angle

variable {R : X → X → Prop} {k : ℕ}

theorem available (R : X → X → Prop) (hr : ∀ x, R x x) :
    W_inf (menu R) (goals (univ : Finset X)) = 0 := by
  obtain ⟨x,hx,hx',_⟩ := exists_max_infDist_globalClosure (menu R)
    (goals_compact (univ : Finset X)) ⟨0,Set.mem_insert _ _⟩
  rw [← hx']
  apply Metric.infDist_zero_of_mem
  apply subset_closure
  rcases hx with rfl|⟨a,_,rfl⟩
  · exact Set.mem_iUnion.mpr ⟨Classical.arbitrary _,Set.mem_insert _ _⟩
  let i : Legal R := ⟨{a},by
    intro x hx y hy
    simp only [mem_singleton] at hx hy
    subst x y
    exact hr a⟩
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_insert_of_mem _ ⟨a,mem_singleton_self _,rfl⟩⟩

theorem encode [Nonempty A] {p : X → A} (hp : Fits R p) :
    error R (Fintype.card A) = 0 := by
  have hn : (goals (univ : Finset X)).Nonempty := ⟨0,Set.mem_insert _ _⟩
  have hk : 0 < Fintype.card A := Fintype.card_pos
  apply le_antisymm
  · apply (W_le_iff_closed_nbhd_cover (menu R) (goals_compact univ) hn hk 0).mpr
    let S (a : A) : Legal R := ⟨univ.filter (fun x => p x = a),by
      intro x hx y hy
      exact hp x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)⟩
    refine ⟨univ.image S,univ_nonempty.image _,card_image_le.trans (by simp),?_⟩
    rintro z (rfl|⟨x,_,rfl⟩)
    · obtain ⟨a⟩ := ‹Nonempty A›
      refine Set.mem_iUnion₂.mpr ⟨S a,mem_image_of_mem _ (mem_univ _),?_⟩
      change strategyErr (menu R) (S a) 0 ≤ 0
      rw [strategyErr_eq_infDist_S,Metric.infDist_zero_of_mem
        (show (0:ℝ) ∈ menu R (S a) from Set.mem_insert _ _)]
    refine Set.mem_iUnion₂.mpr ⟨S (p x),mem_image_of_mem _ (mem_univ _),?_⟩
    exact (present (S (p x)) x (by simp [S])).le
  rw [← available R (fun x => hp x x rfl)]
  exact W_inf_le_W _ (goals_compact _) hn (fun _ => ⟨0,Set.mem_insert _ _⟩) hk

/-- The two integer budgets are charged by their product. Each side may
cover by overlapping sets, and there is no transitivity assumption on R. -/
def Coupled (f : X → Y → Bool) (n : ℕ) (t : ℝ) :=
  ∃ (R : X → X → Prop) (a b : ℕ), 0 < a ∧ 0 < b ∧ a*b ≤ n ∧
    error R a ≤ t ∧ error (dual f R) b ≤ t

theorem coupled_iff [Nonempty X] [Nonempty Y] (f : X → Y → Bool)
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < 1) : Coupled f k t ↔ Divided f k := by
  constructor
  · rintro ⟨S,a,b,ha,hb,hc,hu,hv⟩
    obtain ⟨p,hp⟩ := decode ha (hu.trans_lt h₁)
    obtain ⟨q,hq⟩ := decode hb (hv.trans_lt h₁)
    exact (split_compatible f hp hq).mono (by simpa using hc)
  rintro ⟨P,Q,iP,iQ,p,q,u,v,hc,he⟩
  have hP := (inferInstance : Nonempty X).map p
  have hQ := (inferInstance : Nonempty Y).map q
  exact ⟨fun x w => p x = p w,_,_,Fintype.card_pos,Fintype.card_pos,hc,
    (encode (p := p) (fun _ _ h => h)).trans_le h₀,
    (encode (compatible he)).trans_le h₀⟩

end LogRank.Spread
