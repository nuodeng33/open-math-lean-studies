module
public import Ch6Upper.Ch6SevenFlagAccount
public import ReverseBounds.Independent
public import Ch6Upper.Ch6SevenFlagHistoryCompress

@[expose] public section

/-! Actual seven-product rational obstruction, using the original recorded
history theorem and the original independent-point bridge. -/
namespace MF25.SevenFlag
open MultiplicationBudget MultiplicationBudget.AlgebraicBoundary
open MultiplicationBudget.ReverseBounds
open Polynomial BudgetAsymptotics.Circuit KhanBounds

theorem independent_degree_above42 {b r : ℕ} (hp : IndependentPoint b 7 r)
    (hbig : 43≤r) : r=44 := by
  obtain ⟨K,_,_,p,run,hd,hi⟩ := hp
  obtain ⟨n,hn,V,hist,hp⟩ := History.compress_ch6 run .start
  have he : n=7 := by
    by_contra hne
    have hle : n≤6 := by omega
    have hpow := Nat.pow_le_pow_left hle 2
    have hbound := (KhanBounds.history_budget hist).upper hp hi
    norm_num at hpow
    omega
  subst n
  obtain ⟨_,_,_,hr,_,_⟩ := actual_seven_independent_flag hist hp hd hbig hi
  exact hr

theorem noIdentity_seven_ge43_only44 {r : ℕ} (hr : 43 ≤ r) (h : NoIdentity 7 r) : r = 44 :=
  independent_degree_above42 (point_of_noIdentity h) hr

theorem noIdentity_seven_43_false : ¬ NoIdentity 7 43 := by
  intro h
  have he := noIdentity_seven_ge43_only44 (r:=43) (by decide) h
  omega

theorem noIdentity_seven_above44_false {r : ℕ} (hr : 44 < r) : ¬ NoIdentity 7 r := by
  intro h
  have he := noIdentity_seven_ge43_only44 (by omega : 43 ≤ r) h
  omega

theorem denseAt_seven_43_false : ¬ DenseAt 7 43 :=
  fun h => noIdentity_seven_43_false (of_dense h)

theorem denseAt_seven_above44_false {r : ℕ} (hr : 44 < r) : ¬ DenseAt 7 r :=
  fun h => noIdentity_seven_above44_false hr (of_dense h)

/-- The original upper obstruction pinpoints the algebraic boundary once an
actual degree-44 open image has been proved. The final consumer supplies that
independently checked positive witness, not an extra hypothesis. -/
theorem D_seven_eq44_of_noIdentity (h44 : NoIdentity 7 44) : D 7 = 44 := by
  apply le_antisymm
  · by_contra! h
    exact noIdentity_seven_above44_false h (D_greatest 7).1
  · exact (D_greatest 7).2 h44

#print axioms noIdentity_seven_ge43_only44
#print axioms noIdentity_seven_43_false
#print axioms noIdentity_seven_above44_false
#print axioms denseAt_seven_43_false
#print axioms denseAt_seven_above44_false
#print axioms D_seven_eq44_of_noIdentity
end MF25.SevenFlag
