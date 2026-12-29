import DyadQuot

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable {C L : Type} [AddCommGroup C] [AddCommGroup L]
variable {U : C →+ L} {v : ℕ → L} {A : C} {t : ℕ → C}

theorem noBounded (h : Lift U v A t) (f : L →+ H) (hf : ∀ c, f (U c) = 0)
    (hfin : Set.Finite (Set.range f)) (i : ℕ) : f (v i) = 0 := by
  let : Finite f.range := hfin
  have hz (c) : f.rangeRestrict (U c) = 0 := Subtype.ext (hf c)
  exact congrArg Subtype.val (finite_all (annihilate h _ hz) i)

theorem allPaths (h : Lift U v A t) (hno : ¬∃ c, U c = v 0)
    (y : ℕ → Phase) :
    Chain y ↔ ∃ f : L →+ Phase, (∀ c, f (U c) = 0) ∧ ∀ i, f (v i) = y i := by
  have ht := quotChain h
  have hn : cut U v 0 ≠ 0 := mt cut_zero.mp hno
  constructor
  · intro hy
    obtain ⟨g,hg⟩ := (all_directions ht hn y).mp hy
    refine ⟨g.comp (QuotientAddGroup.mk' U.range),?_,hg⟩
    intro c
    have e : QuotientAddGroup.mk' U.range (U c) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨c,rfl⟩
    rw [AddMonoidHom.comp_apply,e,map_zero]
  · rintro ⟨f,e,hf⟩
    rw [← funext hf]
    exact annihilate h f e

theorem completeTest (h : Lift U v A t) :
    (∃ c, U c = v 0) ↔ ∀ f : L →+ Phase, (∀ c, f (U c) = 0) → f (v 0) ≠ half := by
  constructor
  · rintro ⟨c,hc⟩ f hf
    rw [←hc,hf]
    exact half_ne.symm
  · intro hf
    by_contra he
    obtain ⟨g,hg,hy⟩ := (fail_iff_half h).mp he
    exact hf g hg hy

theorem entire (h : Lift U v A t) :
    (∀ M : ℕ, M ≠ 0 → ∃ c y, U c = v 0 - M • y) ∧
    ((¬∃ c, U c = v 0) ↔ ∃ f : L →+ Phase, (∀ c, f (U c) = 0) ∧
      f (v 0) = half ∧ ¬Set.Finite (Set.range f) ∧
      ∀ n, addOrderOf (f (v n)) = 2^(n+1)) := by
  refine ⟨fun _ => allModuli h,?_,?_⟩
  · intro e
    obtain ⟨f,hf,g⟩ := (fail_iff_half h).mp e
    have hn : f (v 0) ≠ 0 := g.symm ▸ half_ne
    exact ⟨f,hf,g,fun ht => hn (noBounded h f hf ht 0),
      exactOrder (annihilate h f hf) hn⟩
  · rintro ⟨f,hf,g,_⟩
    exact (fail_iff_half h).mpr ⟨f,hf,g⟩

end Dyad
