module

public import PolygonXCStatementCore

public import PolygonXC.Guard
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! A guard pattern inside 14 disjoint original blocks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Blocks

private lemma mono_five {a b c d e : Fin 14}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    StrictMono ![a,b,c,d,e] := by
  apply (Fin.strictMono_iff_lt_succ (n := 4)).mpr
  intro i
  fin_cases i
  · exact hab
  · exact hbc
  · exact hcd
  · exact hde

/-- The four exterior positions serve only as padding in the five-slot interface. -/
def Found (X S : Spans) : Prop :=
  ∃ (d : Colour) (g : Fin 5 → Fin 14), StrictMono g ∧ Suitable d (X ∘ g) (S ∘ g)

private theorem unflip {X S : Spans} (h : Found (flip true X) (flip true S)) : Found X S := by
  obtain ⟨⟨b,k⟩,g,hg,hr⟩ := h
  refine ⟨(!b,k),fun i => (g i.rev).rev, ?_, ?_⟩
  · exact fun _ _ hij => Fin.rev_lt_rev.mpr (hg (Fin.rev_lt_rev.mpr hij))
  · cases b <;> simp [Suitable, flip, Function.comp_def] at hr ⊢ <;> exact hr

private theorem unswap {X S : Spans} (h : Found S X) : Found X S := by
  obtain ⟨⟨b,k⟩,g,hg,hr⟩ := h
  fin_cases k
  · refine ⟨(b,0),g,hg,?_⟩
    change Uniform (flip b (S ∘ g)) (flip b (X ∘ g)) at hr
    change Uniform (flip b (X ∘ g)) (flip b (S ∘ g))
    exact ⟨(mul_comm _ _).le.trans (hr.down.trans_eq (mul_comm _ _)),
      (mul_comm _ _).le.trans (hr.up.trans_eq (mul_comm _ _))⟩
  · exact ⟨(b,2),g,hg,hr⟩
  · exact ⟨(b,1),g,hg,hr⟩

variable {X S : Spans} {a b c d : Fin 14}

private theorem uniform_three (px : ∀ i, 0 < X i) (ps : ∀ i, 0 < S i)
    (ha : 1 < a) (hab : a < b) (hbc : b < c)
    (xb : X a ≤ X b) (xc : X a ≤ X c) (sb : S a ≤ S b) (sc : S a ≤ S c) :
    Found X S := by
  refine ⟨(false,0), ![0,1,a,b,c], mono_five (by decide) ha hab hbc, ?_⟩
  change Uniform _ _
  exact ⟨mul_le_mul xc sb (ps _).le (px _).le, mul_le_mul xb sc (ps _).le (px _).le⟩

private theorem second (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hx : X b ≤ X d) (hs : S b ≤ S a) (hh : X b * S b ≤ X d * S c) : Found X S := by
  refine ⟨(false,1), ![0,a,b,c,d], mono_five ha hab hbc hcd, ?_⟩
  change Skew _ _
  exact ⟨hx,hs,hh⟩

private theorem third (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 13)
    (hs : S c ≤ S a) (hx : X c ≤ X d) (hh : S c * X c ≤ S a * X b) : Found X S := by
  refine ⟨(true,2), ![a,b,c,d,13], mono_five hab hbc hcd hd, ?_⟩
  change Skew _ _
  exact ⟨hs,hx,hh⟩

/-- If the two middle blocks are dominated by the outer slope and width,
    choose the middle block with smaller product. -/
private theorem dominated_pair (px : ∀ i, 0 < X i) (ps : ∀ i, 0 < S i)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 13)
    (xb : X b ≤ X d) (xc : X c ≤ X d) (sb : S b ≤ S a) (sc : S c ≤ S a) :
    Found X S := by
  rcases le_total (X b * S b) (X c * S c) with h | h
  · exact second ha hab hbc hcd xb sb
      (h.trans (mul_le_mul_of_nonneg_right xc (ps c).le))
  · apply third hab hbc hcd hd sc xc
    rw [mul_comm, mul_comm (S a)]
    exact h.trans (mul_le_mul_of_nonneg_left sb (px b).le)

/-- A drop before a later maximum of X is sufficient, irrespective of S c. -/
private theorem early_drop (px : ∀ i, 0 < X i) (ps : ∀ i, 0 < S i)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 13)
    (xb : X b ≤ X d) (xc : X c ≤ X d) (sb : S b ≤ S a) : Found X S := by
  rcases le_total (S b) (S c) with h | h
  · exact second ha hab hbc hcd xb sb (mul_le_mul xb h (ps b).le (px d).le)
  · exact dominated_pair px ps ha hab hbc hcd hd xb xc sb (h.trans sb)


private structure Peak (X : Spans) (d : Fin 14) : Prop where
  left : 2 ≤ d
  right : d ≤ 11
  high : ∀ i, 2 ≤ i → i ≤ 11 → X i ≤ X d

private lemma peak_exists (X : Spans) : ∃ d, Peak X d := by
  let F := Finset.univ.filter (fun i : Fin 14 => 2 ≤ i ∧ i ≤ 11)
  have hF : F.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,by decide⟩⟩
  obtain ⟨d, hd, hmax⟩ := F.exists_max_image X hF
  have h := (Finset.mem_filter.mp hd).2
  exact ⟨d, h.1, h.2, fun i hi hj => hmax i (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hi,hj⟩)⟩

private lemma Peak.rev (h : Peak X d) : Peak (flip true X) d.rev := by
  refine ⟨Fin.rev_le_rev.mpr h.right, Fin.rev_le_rev.mpr h.left, ?_⟩
  intro i hi hj
  simp only [flip, ite_true, Fin.rev_rev]
  exact h.high i.rev (Fin.rev_le_rev.mpr hj) (Fin.rev_le_rev.mpr hi)

private lemma early_growth (px : ∀ i, 0 < X i) (ps : ∀ i, 0 < S i)
    (hp : Peak X d) (hd : 5 < d) (nb : ¬ Found X S) (i : Fin 14)
    (hi : 2 < i) (hj : i < 5) : S 2 ≤ S i := by
  by_contra! h
  exact nb (early_drop px ps (by decide : (0 : Fin 14) < 2) hi hj hd
    (hp.right.trans_lt (by decide)) (hp.high i hi.le (hj.le.trans (by decide)))
    (hp.high 5 (by decide) (by decide)) h.le)

/-- With four positions before both maxima, the first position is dominated
    in both coordinates by positions two and three, or a one-sided drop works. -/
private theorem early_four {e : Fin 14} (px : ∀ i, 0 < X i) (ps : ∀ i, 0 < S i)
    (hx : Peak X d) (hs : Peak S e) (hd : 5 < d) (he : 5 < e) : Found X S := by
  by_contra nb
  have gs := early_growth px ps hx hd nb
  have gx := early_growth ps px hs he (fun h => nb (unswap h))
  exact nb (uniform_three px ps (by decide : (1 : Fin 14) < 2)
    (by decide : (2 : Fin 14) < 3) (by decide : (3 : Fin 14) < 4)
    (gx 3 (by decide) (by decide)) (gx 4 (by decide) (by decide))
    (gs 3 (by decide) (by decide)) (gs 4 (by decide) (by decide)))

private theorem middle_pair {e : Fin 14} (px : ∀ i, 0 < X i) (ps : ∀ i, 0 < S i)
    (hx : Peak X d) (hs : Peak S e) (hd : 7 < d) (he : e ≤ 5) : Found X S :=
  dominated_pair px ps ((by decide : (0 : Fin 14) < 2).trans_le hs.left)
    (he.trans_lt (by decide : (5 : Fin 14) < 6)) (by decide : (6 : Fin 14) < 7)
    hd (hx.right.trans_lt (by decide)) (hx.high 6 (by decide) (by decide))
    (hx.high 7 (by decide) (by decide)) (hs.high 6 (by decide) (by decide))
    (hs.high 7 (by decide) (by decide))

/-- Ten candidates suffice. The two maxima either have four positions to one
    side, or have two positions between them. Equality of statistics is allowed. -/
theorem choose_five (X S : Spans) (px : ∀ i, 0 < X i) (ps : ∀ i, 0 < S i) :
    ∃ (d : Colour) (g : Fin 5 → Fin 14), StrictMono g ∧ Suitable d (X ∘ g) (S ∘ g) := by
  obtain ⟨d, hd⟩ := peak_exists X
  obtain ⟨e, he⟩ := peak_exists S
  by_cases h : 5 < d ∧ 5 < e
  · exact early_four px ps hd he h.1 h.2
  by_cases g : d ≤ 7 ∧ e ≤ 7
  · exact unflip (early_four (fun i => px i.rev) (fun i => ps i.rev) hd.rev he.rev
      (Fin.rev_lt_rev.mpr ((g.1).trans_lt (by decide : (7 : Fin 14) < 8)))
      (Fin.rev_lt_rev.mpr ((g.2).trans_lt (by decide : (7 : Fin 14) < 8))))
  rcases le_or_gt d 5 with dl | dr
  · exact unswap (middle_pair ps px he hd
      (lt_of_not_ge fun h' => g ⟨dl.trans (by decide), h'⟩) dl)
  · have el : e ≤ 5 := le_of_not_gt fun er => h ⟨dr,er⟩
    exact middle_pair px ps hd he (lt_of_not_ge fun h' => g ⟨h',el.trans (by decide)⟩) el

end PolygonXC.Blocks
