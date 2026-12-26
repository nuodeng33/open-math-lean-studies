module

public import RankCompetition.NR01.TransferCoeff
public import RankCompetition.NR01.TransferUnit

/-! A local criterion at a vertex of a coordinate slice. The projected
deficit is a quadratic form in the coordinates active at the base
vertex whenever each has a complementary positive coordinate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon Odd.Slice Quadratic

variable {n r : ℕ} [NeZero n] {p : Pair n r} {x : LiftVertices p}

def opening (p : Pair n r) (x z : LiftVertices p) (i : act p x) := z.val i.val

def Complementary (p : Pair n r) (x : LiftVertices p) :=
  ∀ i : act p x, ∃ k, x.val k ≠ 0 ∧ ∀ z : LiftVertices p, opening p x z i ≠ 0 → z.val k = 0

def UnitStar (p : Pair n r) (x : LiftVertices p) :=
  ∀ y : LiftVertices p, (act p x \ act p y).card ≤ 1 → deficit p y = 0

lemma UnitStar.center (hs : UnitStar p x) : deficit p x = 0 := hs x (by simp)

lemma Complementary.rows (h : Complementary p x) :
    ∃ c : act p x → act p x → ℝ, ∀ z : LiftVertices p, ∀ i : act p x,
      opening p x z i ≠ 0 → ∑ j, c i j * opening p x z j = 1 := by
  suffices he : ∀ i : act p x, ∃ c : act p x → ℝ, ∀ z : LiftVertices p,
      opening p x z i ≠ 0 → ∑ j, c j * opening p x z j = 1 by
    choose c hc using he
    exact ⟨c,fun z i => hc i z⟩
  intro i
  obtain ⟨k,hk,hz⟩ := h i
  obtain ⟨a,ha⟩ := represented (W := p.dir) (b := p.base) (LinearMap.proj k) x
  refine ⟨fun j => -a j / x.val k,?_⟩
  intro z he
  calc
    _ = (-(∑ j : active x.val, a j * z.val j.val)) / x.val k := by
      rw [← sum_neg_distrib,Finset.sum_div]
      apply sum_congr rfl
      intro j _
      unfold opening
      ring
    _ = 1 := by
      rw [← ha]
      change -(z.val k - x.val k) / x.val k = 1
      rw [hz z he,zero_sub,neg_neg,div_self hk]

lemma Complementary.form (h : Complementary p x) (hs : deficit p x = 0) :
    ∃ Q : act p x → act p x → ℝ, (∀ i j, Q i j = Q j i) ∧
      ∀ z : LiftVertices p, 2 * deficit p z = Quadratic.form Q (opening p x z) := by
  obtain ⟨a,ha⟩ := represented (W := p.dir) (b := p.base)
    (Complex.reCLM.toLinearMap.comp p.project) x
  obtain ⟨b,hb⟩ := represented (W := p.dir) (b := p.base)
    (Complex.imCLM.toLinearMap.comp p.project) x
  change act p x → ℝ at a b
  obtain ⟨c,hc⟩ := h.rows
  refine ⟨circle (p.project x.val).re (p.project x.val).im a b c,circle_symm _ _ _ _ _,?_⟩
  intro z
  rw [form_circle _ _ _ _ _ _ (hc z)]
  have hr : (p.project z.val).re - (p.project x.val).re =
      ∑ i : act p x, a i * opening p x z i := ha z
  have hi : (p.project z.val).im - (p.project x.val).im =
      ∑ i : act p x, b i * opening p x z i := hb z
  rw [← hr,← hi,add_sub_cancel,add_sub_cancel]
  unfold deficit at hs ⊢
  linarith

lemma reset_unit (hn : 3 ≤ n) (h : Complementary p x) (hs : UnitStar p x)
    (hw : Witnesses (opening p x) (fun z => 2 * deficit p z))
    {y z : LiftVertices p} (hy : deficit p y = 0)
    (hz : act p x \ act p z ⊆ act p x \ act p y) : deficit p z = 0 := by
  obtain ⟨Q,hq,hf⟩ := h.form hs.center
  have hsub (i : act p x) (hi : opening p x y i = 0) : opening p x z i = 0 := by
    by_contra he
    have hh := hz (mem_sdiff.mpr ⟨i.property,fun h₀ => he ((mem_active (x := z.val)).mp h₀)⟩)
    exact (mem_sdiff.mp hh).2 (mem_active.mpr hi)
  have he := hereditary (fun u i => u.property.1.2 _) (fun u => mul_nonneg
    (by norm_num : (0:ℝ) ≤ 2) (deficit_nonneg hn p u)) hw hq hf (by rw [hy,mul_zero]) hsub
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

end RankCompetition.NR01.Transfer
