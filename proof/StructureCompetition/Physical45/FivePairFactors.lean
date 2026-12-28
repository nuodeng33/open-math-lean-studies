module
public import StructureCompetition.Physical45.FiveWitness0
public import StructureCompetition.Physical45.FiveWitness1
public import StructureCompetition.Physical45.FiveWitness2
public import StructureCompetition.Physical45.FiveWitness3
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Marks45
noncomputable section
def markRecord (k p q : ℝ) : Ordered := (shared5 k,scaled k (markData p),scaled k (markData q),p,q)
def pairChart (k p q : ℝ) : Chart := forget (markRecord k p q)
theorem pair_positions {k p q : ℝ} (h : p<q) :
 minus (pairChart k p q)=p ∧ plus (pairChart k p q)=q :=
 selected_positions (d := markRecord k p q) h
theorem pair_positive {k p q : ℝ} (h : p<q) : 0<discriminant (pairChart k p q) :=
 forget_positive (d := markRecord k p q) h
theorem pair_factor_row {k p q : ℝ} (hpq : p<q) (i : ℕ)
 (ap : arm (shared5 k) (scaled k (markData p)) p i = quintic k i+p*(sextic k i-quintic k i))
 (aq : arm (shared5 k) (scaled k (markData q)) q i = quintic k i+q*(sextic k i-quintic k i)) :
 hi (pairChart k p q) i = sextic k i ∧ lo (pairChart k p q) i = quintic k i := by
 let z := pairChart k p q
 have hd : 0<discriminant z := pair_positive hpq
 obtain ⟨h1,h2⟩ := pair_positions (k:=k) hpq
 have co := ordered_forget (d:=markRecord k p q) hpq
 have ip := congrArg (fun d : Ordered => d.2.1) co
 have iq := congrArg (fun d : Ordered => d.2.2.1) co
 change interpolate (pairChart k p q) (minus (pairChart k p q)) = scaled k (markData p) at ip
 change interpolate (pairChart k p q) (plus (pairChart k p q)) = scaled k (markData q) at iq
 rw [h1] at ip
 rw [h2] at iq
 have hp := arm_row ((position_roots hd.le).mpr (Or.inr h1.symm)) i
 have hq := arm_row ((position_roots hd.le).mpr (Or.inl h2.symm)) i
 have frame : z.1=shared5 k := rfl
 rw [frame, ip, ap] at hp
 rw [frame, iq, aq] at hq
 have e8 : shared5 k 8 = -1 := by rfl
 rw [e8] at hp hq
 have diff : (p-q)*((hi z i-lo z i)-(sextic k i-quintic k i))=0 := by linear_combination hq-hp
 have e := (mul_eq_zero.mp diff).resolve_left (sub_ne_zero.mpr hpq.ne)
 have ef : hi z i-lo z i = sextic k i-quintic k i := sub_eq_zero.mp e
 have eg : lo z i=quintic k i := by linear_combination -hp-p*ef
 exact ⟨by linarith only [ef,eg],eg⟩
private theorem outside (z : Chart) (k : ℝ) (n : ℕ) (e : 24<degreeAt n)
 (ef : sextic k n=0) (eg : quintic k n=0) : hi z n=sextic k n ∧ lo z n=quintic k n := by
 rw [ef,eg]
 exact ⟨(hi_eq z n).trans (ite_eq_right (not_le.mpr e)),(lo_eq z n).trans (ite_eq_right (not_le.mpr (by omega)))⟩
theorem pair_factors {k p q : ℝ} (hk : k^3=alpha5) (hpq : p<q) (hp : marks5 p=0) (hq : marks5 q=0) (n : ℕ) (hn : n<48) :
 hi (pairChart k p q) n=sextic k n ∧ lo (pairChart k p q) n=quintic k n := by
 interval_cases n
 · exact pair_factor_row hpq 0 (markRow0 hk hp) (markRow0 hk hq)
 · exact pair_factor_row hpq 1 (markRow1 hk hp) (markRow1 hk hq)
 · exact pair_factor_row hpq 2 (markRow2 hk hp) (markRow2 hk hq)
 · exact pair_factor_row hpq 3 (markRow3 hk hp) (markRow3 hk hq)
 · exact pair_factor_row hpq 4 (markRow4 hk hp) (markRow4 hk hq)
 · exact pair_factor_row hpq 5 (markRow5 hk hp) (markRow5 hk hq)
 · exact pair_factor_row hpq 6 (markRow6 hk hp) (markRow6 hk hq)
 · exact outside _ _ 7 (by decide) rfl rfl
 · exact outside _ _ 8 (by decide) rfl rfl
 · exact outside _ _ 9 (by decide) rfl rfl
 · exact outside _ _ 10 (by decide) rfl rfl
 · exact outside _ _ 11 (by decide) rfl rfl
 · exact pair_factor_row hpq 12 (markRow12 hk hp) (markRow12 hk hq)
 · exact pair_factor_row hpq 13 (markRow13 hk hp) (markRow13 hk hq)
 · exact pair_factor_row hpq 14 (markRow14 hk hp) (markRow14 hk hq)
 · exact pair_factor_row hpq 15 (markRow15 hk hp) (markRow15 hk hq)
 · exact pair_factor_row hpq 16 (markRow16 hk hp) (markRow16 hk hq)
 · exact pair_factor_row hpq 17 (markRow17 hk hp) (markRow17 hk hq)
 · exact outside _ _ 18 (by decide) rfl rfl
 · exact outside _ _ 19 (by decide) rfl rfl
 · exact outside _ _ 20 (by decide) rfl rfl
 · exact outside _ _ 21 (by decide) rfl rfl
 · exact outside _ _ 22 (by decide) rfl rfl
 · exact outside _ _ 23 (by decide) rfl rfl
 · exact pair_factor_row hpq 24 (markRow24 hk hp) (markRow24 hk hq)
 · exact pair_factor_row hpq 25 (markRow25 hk hp) (markRow25 hk hq)
 · exact pair_factor_row hpq 26 (markRow26 hk hp) (markRow26 hk hq)
 · exact pair_factor_row hpq 27 (markRow27 hk hp) (markRow27 hk hq)
 · exact pair_factor_row hpq 28 (markRow28 hk hp) (markRow28 hk hq)
 · exact pair_factor_row hpq 29 (markRow29 hk hp) (markRow29 hk hq)
 · exact outside _ _ 30 (by decide) rfl rfl
 · exact outside _ _ 31 (by decide) rfl rfl
 · exact outside _ _ 32 (by decide) rfl rfl
 · exact outside _ _ 33 (by decide) rfl rfl
 · exact outside _ _ 34 (by decide) rfl rfl
 · exact outside _ _ 35 (by decide) rfl rfl
 · exact pair_factor_row hpq 36 (markRow36 hk hp) (markRow36 hk hq)
 · exact pair_factor_row hpq 37 (markRow37 hk hp) (markRow37 hk hq)
 · exact pair_factor_row hpq 38 (markRow38 hk hp) (markRow38 hk hq)
 · exact pair_factor_row hpq 39 (markRow39 hk hp) (markRow39 hk hq)
 · exact pair_factor_row hpq 40 (markRow40 hk hp) (markRow40 hk hq)
 · exact pair_factor_row hpq 41 (markRow41 hk hp) (markRow41 hk hq)
 · exact outside _ _ 42 (by decide) rfl rfl
 · exact outside _ _ 43 (by decide) rfl rfl
 · exact outside _ _ 44 (by decide) rfl rfl
 · exact outside _ _ 45 (by decide) rfl rfl
 · exact outside _ _ 46 (by decide) rfl rfl
 · exact outside _ _ 47 (by decide) rfl rfl
#print axioms pair_factors
end
end StructureCompetition.Physical45.Radial
