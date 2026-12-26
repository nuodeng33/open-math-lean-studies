module

public import RankCompetition.NR01.RefinedGrid

/-!
Bounds for the same refined covering number on either side.
The use of the infimum is justified by an explicit nonempty family.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

theorem singleton_cover (hn : 3 ≤ n) : ∃ R : Family n (Fin (n*n)), Covers R (slack n) := by
  let R : Family n (Fin n × Fin n) :=
    ⟨fun i p => i = p.1 ∧ slack n p.1 p.2 ≠ 0,fun j p => j = p.2⟩
  let e : Fin (n*n) ≃ Fin n × Fin n := Fintype.equivFinOfCardEq (by simp) |>.symm
  refine ⟨R.pull e,?_⟩
  have hh (i j : Fin n) (a : Fin (n*n)) :
      (R.pull e).hits i j a ↔ e a = (i,j) ∧ slack n i j ≠ 0 := by
    change (i = (e a).1 ∧ slack n (e a).1 (e a).2 ≠ 0) ∧ j = (e a).2 ↔ _
    simp only [Prod.ext_iff]
    constructor
    · rintro ⟨⟨rfl,h⟩,rfl⟩
      exact ⟨⟨rfl,rfl⟩,h⟩
    rintro ⟨⟨he,hf⟩,hw⟩
    exact ⟨⟨he.symm,by rwa [he,hf]⟩,hf.symm⟩
  have get (i j : Fin n) (h : slack n i j ≠ 0) : (R.pull e).hits i j (e.symm (i,j)) :=
    (hh _ _ _).mpr ⟨e.apply_symm_apply _,h⟩
  refine ⟨fun i j a h => ((hh _ _ _).mp h).2, fun i j h => ⟨_,get i j h⟩,?_⟩
  intro i j p q he
  have ha := (upper n hn).nonneg
  have hp := lt_of_le_of_lt (mul_nonneg (ha i q) (ha j p)) he
  refine ⟨_,_,e.symm.injective.ne ?_,.inl (get _ _ (left_ne_zero_of_mul hp.ne')),
    .inr (get _ _ (right_ne_zero_of_mul hp.ne'))⟩
  intro h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact (lt_irrefl _ he)

theorem attained (hn : 3 ≤ n) :
    ∃ R : Family n (Fin (rrcb (slack n))), Covers R (slack n) :=
  Nat.sInf_mem (s:={r : ℕ | ∃ R : Family n (Fin r), Covers R (slack n)})
    ⟨_,singleton_cover hn⟩

theorem lower (hn : 3 ≤ n) : Nat.clog 2 n ≤ rrcb (slack n) := by
  obtain ⟨R,h⟩ := attained hn
  let f (j : Fin n) := univ.filter (R.col j)
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn'
    obtain ⟨x,hp,hz⟩ := sepRow hn hn'
    obtain ⟨a,ha,hb⟩ := h.support x i hp.ne'
    have hh : a ∈ f i := mem_filter.mpr ⟨mem_univ _,hb⟩
    rw [he] at hh
    exact h.valid x j a ⟨ha,(mem_filter.mp hh).2⟩ hz
  apply Nat.clog_le_of_le_pow
  simpa using Fintype.card_le_of_injective f hi

theorem bound (hn : 3 ≤ n) (hq : 3 ≤ q) (hm : 0 < m)
    (hc : m*q ≤ m.choose (m/2)) (ht : n ≤ q^t) :
    rrcb (slack n) ≤ t*m + 2*prediction q + 2 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨g⟩ := gray (by omega : 0 < q) t
  obtain ⟨C⟩ := symbols hc
  obtain ⟨B⟩ := screen hq
  have hu := upper_of_double (upper n hn).nonneg (grid_double g C B hn ht)
  simpa [Labels,ZMod.card,Fintype.card_sum,Fintype.card_prod,add_assoc,
    mul_comm (prediction q) 2] using hu

end RankCompetition.NR01.Refined
