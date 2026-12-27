module

public import RankCompetition.NR01.GaleTenDirections
public import RankCompetition.NR01.GaleTenTables

/-!
# Cyclic coordinates of the forty roots
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Forty

variable {a b c d i j k l p q r s : Fin 40}

open RankCompetition.NR01.Transfer Scene
open scoped ComplexConjugate

structure Chart where
  origin : Fin 40
  back : Bool

namespace Chart

def pos (D : Chart) (x : Fin 40) : Fin 40 :=
  if D.back then D.origin-x else x-D.origin

instance : CoeFun Chart (fun _ => Fin 40 → Fin 40) := ⟨pos⟩

variable (D : Chart)

@[simp] theorem zero : D D.origin = 0 := by simp [pos]

theorem inj : Function.Injective D := by
  intro x y h
  unfold pos at h
  split at h
  · exact sub_right_inj.mp h
  exact sub_left_inj.mp h

theorem surj : Function.Surjective D := by
  intro x
  by_cases h : D.back = true
  · exact ⟨D.origin-x,by simp [pos,h]⟩
  exact ⟨x+D.origin,by simp [pos,h]⟩

theorem gap_pos (x y : Fin 40) : gap (D x) (D y) = gap x y := by
  unfold gap pos
  split
  · rw [show D.origin-x-(D.origin-y) = y-x by abel,
      show D.origin-y-(D.origin-x) = x-y by abel,min_comm]
  rw [show x-D.origin-(y-D.origin) = x-y by abel,
      show y-D.origin-(x-D.origin) = y-x by abel]

theorem gap_one (x y : Fin 40) : gap x y = 1 ↔ nextTo x y := by
  unfold gap nextTo
  have hv : (1 : Fin 40).val = 1 := rfl
  rw [Fin.val_sub,Fin.val_sub]
  simp only [Fin.ext_iff,Fin.val_add,hv]
  omega

theorem side (x y : Fin 40) : nextTo (D x) (D y) ↔ nextTo x y := by
  rw [← gap_one,← gap_one,gap_pos]

theorem delta (a b : Fin 40) :
    (b-a).val = if a.val ≤ b.val then b.val-a.val else 40-a.val+b.val := by
  rw [Fin.val_sub]
  split <;> omega

theorem length_order (x y z : Fin 40) :
    Around x y z ↔ 0 < (y-x).val ∧ (y-x).val < (z-x).val := by
  rw [delta,delta]
  unfold Around
  split_ifs <;> omega

theorem shift_order (x y z o : Fin 40) :
    Around (x-o) (y-o) (z-o) ↔ Around x y z := by
  rw [length_order,length_order,show y-o-(x-o)=y-x by abel,show z-o-(x-o)=z-x by abel]

theorem back_order (x y z o : Fin 40) :
    Around (o-x) (o-y) (o-z) ↔ Around x z y := by
  rw [length_order,length_order,show o-y-(o-x)=x-y by abel,show o-z-(o-x)=x-z by abel]
  simp only [delta]
  split_ifs <;> omega

theorem orientation (x y z : Fin 40) :
    Around (D x) (D y) (D z) ↔ if D.back then Around x z y else Around x y z := by
  unfold pos
  split
  · exact back_order _ _ _ _
  exact shift_order _ _ _ _

theorem orient_iff (x y z w : Fin 40) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (h : Around x y z ↔ Around x y w) :
    Around (D x) (D y) (D z) ↔ Around (D x) (D y) (D w) := by
  rw [D.orientation,D.orientation]
  split
  · constructor
    · intro hh
      exact (around_cases hxy hxw hyw).resolve_left fun e => hh.reverse (h.mpr e)
    intro hh
    exact (around_cases hxy hxz hyz).resolve_left fun e => hh.reverse (h.mp e)
  exact h

theorem aligned_on (h : aligned a b i j) (hab : a ≠ b) (hai : a ≠ i)
    (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) (hij : i ≠ j) :
    aligned (D a) (D b) (D i) (D j) :=
  ⟨D.orient_iff _ _ _ _ hab hai haj hbi hbj h.1,
    D.orient_iff _ _ _ _ hai hab haj hbi.symm hij h.2⟩

theorem neg_root (i : Fin 40) : root (-i) = conj (root i) := by
  apply mul_left_cancel₀ (nonzero (by decide : 0 < 40) (is_root i))
  rw [← Cubic.add_root,add_neg_cancel,unit_conj (by decide : 0 < 40) (is_root i)]
  rw [root_power,Fin.val_zero,pow_zero]

theorem det_mul (u v s t x y c : ℂ) :
    chordDet (c*u) (c*v) (c*s) (c*t) (c*x) (c*y) = c^3 * chordDet u v s t x y := by
  unfold chordDet
  ring

theorem det (h : chordDet (root a) (root b) (root i) (root j) (root k) (root l) = 0) :
    chordDet (root (D a)) (root (D b)) (root (D i)) (root (D j))
      (root (D k)) (root (D l)) = 0 := by
  unfold pos
  split
  · simp only [sub_eq_add_neg,Cubic.add_root,neg_root]
    rw [det_mul]
    have he := congrArg conj h
    simp only [chordDet,map_add,map_mul,map_sub,map_zero] at he
    unfold chordDet
    rw [he,mul_zero]
  have he (u : Fin 40) : root (u-D.origin) = root (-D.origin) * root u := by
    rw [sub_eq_add_neg,add_comm,Cubic.add_root]
  simp only [he]
  rw [det_mul,h,mul_zero]

theorem choose (h : nextTo a b) : ∃ D : Chart, D a = 0 ∧ D b = 1 := by
  rcases h with rfl|rfl
  · exact ⟨⟨a,false⟩,by simp [pos],by simp [pos]⟩
  exact ⟨⟨b+1,true⟩,by simp [pos],by simp [pos]⟩

end Chart

theorem score_gap (i j : Fin 40) :
    score (root i) (root j) = Real.cos (2 * (gap i j : ℝ) * theta 40) := by
  have eq (u v : Fin 40) : score (root u) (root v) =
      Real.cos (2 * ((u-v).val:ℝ) * theta 40) := by
    rw [score,← Chart.neg_root,← Cubic.add_root,← sub_eq_add_neg,root_re]
    rfl
  unfold gap
  rcases le_total (i-j).val (j-i).val with h|h
  · rw [min_eq_left h,eq]
  rw [min_eq_right h,score_rev,eq]

theorem half (a b : Fin 40) : gap a b ≤ 20 := by
  unfold gap
  rw [Chart.delta,Chart.delta]
  split_ifs <;> omega

theorem shorter (h : gap a b < gap c d) :
    score (root c) (root d) < score (root a) (root b) := by
  rw [score_gap,score_gap]
  have ht := positive_step (by decide : 0 < 40)
  have hb : (gap c d : ℝ) ≤ 20 := by exact_mod_cast half c d
  have ha : (gap a b : ℝ) < gap c d := by exact_mod_cast h
  apply Real.cos_lt_cos_of_nonneg_of_le_pi
  · positivity
  · have hu := full_turn (by decide : 0 < 40)
    norm_num at hu
    nlinarith
  exact mul_lt_mul_of_pos_right (by linarith) ht

theorem farther (h : score (root a) (root b) < score (root c) (root d)) :
    gap c d < gap a b := by
  by_contra! he
  rcases he.eq_or_lt with hh|hh
  · rw [score_gap,score_gap,hh] at h
    exact lt_irrefl _ h
  exact h.not_ge (shorter hh).le

end Forty

end RankCompetition.NR01.Odd.Ten
