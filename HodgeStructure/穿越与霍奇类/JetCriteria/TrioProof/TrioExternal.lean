import TrioPrune
namespace TrioExternal
open TrioCore TrioAtom TrioSpan

def length (v : Row) := |v.a| + |v.b| + |v.c| + |v.e|

def subrow (u v : Row) : Prop := ∀ i, piece (coord u i) (coord v i)

inductive External (d fee : ℤ) : Row → Prop where
  | input (v : Row) (ok : relation d v) (h : cost d v ≤ fee) : External d fee v
  | join {u v : Row} (hu : External d fee u) (hv : External d fee v)
      (h : subrow u (plus u v)) : External d fee (plus u v)

def allExternal (d fee : ℤ) := ∀ v, relation d v → External d fee v

theorem noCut {d fee : ℤ} {v : Row} (e : External d fee v) :
    relation d v ∧ (atom d v → cost d v ≤ fee) := by
  induction e with
  | input v h b => exact ⟨h,fun _ => b⟩
  | @join u v _ _ sub ih jh =>
    refine ⟨relPlus ih.1 jh.1,?_⟩
    intro h
    obtain h0|h1 := h.2.2 u ih.1 sub
    · rw [h0,show plus (basic 0) v=v by cases v; simp [plus,basic]] at h ⊢
      exact jh.2 h
    · rw [←h1] at h ⊢
      exact ih.2 h

theorem costBound {d fee : ℤ} (hd : 3 ≤ d) (h : allExternal d fee) : d^4 ≤ fee := by
  obtain ⟨h0,h1⟩ := TrioBox.expensive hd
  exact le_trans h1 ((noCut (h _ h0.1)).2 h0)

theorem positive {v : Row} (hn : v ≠ basic 0) : 0 < length v := by
  have h0 := abs_le.mp (le_refl |v.a|)
  have h1 := abs_le.mp (le_refl |v.b|)
  have h2 := abs_le.mp (le_refl |v.c|)
  have h3 := abs_le.mp (le_refl |v.e|)
  unfold length
  by_contra! h
  apply hn
  unfold basic
  have eq : v.a = 0 := by omega
  rw [←eq, show -3*v.a=v.b by omega, show 3*v.a=v.c by omega,show -v.a=v.e by omega]

theorem splitAbs (x y : ℤ) (h : piece x y) : |y| = |x| + |y + -1*x| := by
  rcases h with h|h
  · rw [abs_of_nonneg h.1,abs_of_nonneg (by omega : 0 ≤ y),
      abs_of_nonneg (by omega : 0 ≤ y + -1*x)]
    omega
  · rw [abs_of_nonpos h.2,abs_of_nonpos (by omega : y ≤ 0),
      abs_of_nonpos (by omega : y + -1*x ≤ 0)]
    omega

theorem lengthEq {u v : Row} (h : subrow u v) :
    length v = length u + length (plus v (times (-1) u)) := by
  have a := h 0
  have b := h 1
  have c := h 2
  have e := h 3
  simp only [length,plus,times]
  rw [splitAbs u.a v.a (by simpa [coord] using a),
      splitAbs u.b v.b (by simpa [coord] using b),
      splitAbs u.c v.c (by simpa [coord] using c),
      splitAbs u.e v.e (by simpa [coord] using e)]
  omega

theorem assemble {d : ℤ} (hd : 3 ≤ d) (v : Row) (hv : relation d v) :
    External d (2304*d^4) v := by
  by_cases ez : v = basic 0
  · refine External.input _ hv ?_
    rw [ez,TrioCost.baseCost,abs_zero,mul_zero]
    exact mul_nonneg (by decide) (by nlinarith [sq_nonneg (d^2)])
  by_cases ea : atom d v
  · exact .input _ hv (TrioPrune.bounded hd ea)
  have hex : ∃ u : Row, relation d u ∧ subrow u v ∧ u ≠ basic 0 ∧ u ≠ v := by
    by_contra! han
    apply ea
    refine ⟨hv,ez,?_⟩
    intro u hu sub
    by_cases zu : u = basic 0
    · exact .inl zu
    exact .inr (han u hu sub zu)
  obtain ⟨u,hu,sub,nz,neq⟩ := hex
  let w := plus v (times (-1) u)
  have hw : relation d w := relPlus hv (relTimes (-1) hu)
  have vu : plus u w=v := by
    unfold w
    cases v
    simp only [plus,times,Row.mk.injEq]
    omega
  have nw : w ≠ basic 0 := by
    intro hz
    rw [hz,show plus u (basic 0) = u by cases u;simp [basic,plus]] at vu
    exact neq vu
  have le : length v = length u + length w := lengthEq sub
  have hp := positive nz
  have hq := positive nw
  have h1 := assemble hd u hu
  have h2 := assemble hd w hw
  have h3 := External.join h1 h2 (by rw [vu];exact sub)
  rwa [vu] at h3
termination_by (length v).toNat
decreasing_by
  all_goals
    unfold w at le hq
    omega

end TrioExternal
