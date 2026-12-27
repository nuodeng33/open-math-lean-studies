module

public import RA18.MixPacking
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A fixed six-row isometry requires infinitely many relative responses to varying direction tables at the exact threshold. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder Filter Topology
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ} {i : Fin n} {F : Table n r}


/-- Any finite list of preassigned relative coefficients fails, even though
each table has a sparse adaptive response. -/
def InfiniteDemand (V : Frame n r) (F : Table n r) (i : Fin n) (t : ℝ) : Prop :=
  Continuous (fun s : ℝ => (curve F i s).f) ∧ curve F i 0 = F ∧
  (∀ G : Table n r, Reaches V G t ∧ (winning V t G).Nonempty) ∧
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ,
    ∃ s : Fin (N+1) → ℝ, (∀ j, 0 < s j ∧ s j < δ) ∧
      Pairwise (fun j k => Disjoint (winning V t (curve F i (s j)))
        (winning V t (curve F i (s k)))) ∧
      ∀ q : Fin N → Choice n r → ℝ, ∃ j, ∀ k, ¬ Works V t (curve F i (s j)) (q k)

theorem forced {t : ℝ} (ht : 0 < t) (h : Guarantee r t) [NeZero n]
    (hv : Vᵀ * V = 1) (hn : 2 ≤ n) (hw : ∀ j, 0 < w j)
    (he : t = ∑ j, w j) (hi : w i < sq (Vᵀ *ᵥ Pi.single i 1)) (hf : saddle V w F) :
    InfiniteDemand V F i t := by
  subst t
  refine ⟨curve_continuous _ _,start _ _,fun G =>
    ⟨h n V hv G,able (h n V hv G) ht⟩,fun δ hδ N => ?_⟩
  obtain ⟨s,hs,_,hp⟩ := many hv hn hw hi hf hδ (N+1)
  refine ⟨s,hs,hp,fun q => ?_⟩
  by_contra! ha
  choose k hk using ha
  have hin : Function.Injective k := by
    intro j l he
    by_contra hn
    exact Set.disjoint_left.mp (hp hn) (normalize_work (hk j))
      (by rw [he];exact normalize_work (hk l))
  have hle := Fintype.card_le_of_injective _ hin
  simp only [Fintype.card_fin] at hle
  omega

theorem six_infinite :
    ∃ (t : ℝ) (U : Frame 6 3) (F : Table 6 3) (i : Fin 6),
      0 < t ∧ t ≤ 1 ∧ Uᵀ * U = 1 ∧
      (t = 1 ↔ ∀ n : ℕ, 3 < n → Claim n 3) ∧
      Guarantee 3 t ∧ Cap U F t ∧ InfiniteDemand U F i t := by
  obtain ⟨B,U,T,h⟩ := Decoder.six_threshold
  dsimp only at h
  obtain ⟨hv,_,_,_,_,ho,hm,ht,he,_⟩ := h
  have hp := sum_pos (s := univ) (fun j _ => hm.pos j) univ_nonempty
  obtain ⟨i,hi⟩ := hot hv (ht.trans_lt (by norm_num))
  obtain ⟨F,hF⟩ := table_at hv hm.pos ho
  have hg := guarantee hm
  refine ⟨_,U,F,i,hp,ht,hv,he,hg,?_,forced hp hg hv (by decide) hm.pos rfl hi hF⟩
  intro R p hpos hb
  calc
    _ ≤ ∑ S ∈ R, p S * bill (price U T) (F.f S) :=
      sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (sub_nonpos.mp (hF S).1) (hpos S hS)
    _ ≤ _ := by
      simp only [bill,mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      have hh := mul_le_mul_of_nonneg_left (hb j) (hm.pos j).le
      rw [mul_one,mul_sum] at hh
      exact le_trans (sum_le_sum (fun S _ => (mul_left_comm _ _ _).le)) hh

end RA18.Weight.Mixture
