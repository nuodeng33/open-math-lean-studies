import QuarterRankOneGeometry
import QuarterRankBaseOne
import QuarterRankBaseTwo
namespace MultiplicationBudget.BReflection.QuarterRank
open Set Matrix
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {E:Type} [Field E] [CharZero E] [Algebra ℚ E]

def HasMinor (B:Matrix (Fin 3) (Fin 5) E) (r:ℕ):Prop :=
  ∃ rows:Fin r→Fin 3,∃ cols:Fin r→Fin 5,Function.Injective cols ∧ (B.submatrix rows cols).det≠0

omit [CharZero E] in
lemma no_three_D {b:Fin 10→E} (h:¬HasMinor (rankB b) 3) : rankD b=0 := by
  by_contra hn
  exact h ⟨id,Fin.castLE (by decide : 3≤5),Fin.castLE_injective _,hn⟩

omit [CharZero E] in
lemma no_two_m01 {b:Fin 10→E} (h:¬HasMinor (rankB b) 2) : minor01 b=0 := by
  by_contra hn
  let rows:Fin 2→Fin 3:=![0,1]
  let cols:Fin 2→Fin 5:=![0,1]
  have hd:((rankB b).submatrix rows cols).det=minor01 b := by
    rw [Matrix.det_fin_two]
    rfl
  exact h ⟨rows,cols,by decide,fun H=>hn (hd.symm.trans H)⟩

omit [CharZero E] in
lemma no_two_m02 {b:Fin 10→E} (h:¬HasMinor (rankB b) 2) : minor02 b=0 := by
  by_contra hn
  let rows:Fin 2→Fin 3:=![0,1]
  let cols:Fin 2→Fin 5:=![0,2]
  have hd:((rankB b).submatrix rows cols).det=minor02 b := by
    rw [Matrix.det_fin_two]
    rfl
  exact h ⟨rows,cols,by decide,fun H=>hn (hd.symm.trans H)⟩

omit [CharZero E] [Algebra ℚ E] in
lemma no_one_zero {B:Matrix (Fin 3) (Fin 5) E} (h:¬HasMinor B 1) : B=0 := by
  funext i j
  by_contra hn
  let rows:Fin 1→Fin 3:=fun _=>i
  let cols:Fin 1→Fin 5:=fun _=>j
  apply h
  refine ⟨rows,cols,fun a b _=>Subsingleton.elim a b,?_⟩
  rw [Matrix.det_fin_one]
  exact hn

omit [CharZero E] [Algebra ℚ E] in
lemma has_zero_minor (B:Matrix (Fin 3) (Fin 5) E):HasMinor B 0 := by
  refine ⟨Fin.elim0,Fin.elim0,fun a=>Fin.elim0 a,?_⟩
  simp

theorem chartOne_impossible (z:Source E) (hz:ZeroRows z) (hm:z 23=1)
    (hi:AlgebraicIndependent ℚ (fixedOut z)) : False := by
  classical
  by_cases h3:HasMinor (rankB (base10 z)) 3
  · obtain ⟨rows,cols,hc,hd⟩:=h3
    exact chartOne_minor_impossible z hz hm hi (by decide) rows cols hc hd (rank_range_le _)
  by_cases h2:HasMinor (rankB (base10 z)) 2
  · obtain ⟨rows,cols,hc,hd⟩:=h2
    exact chartOne_minor_impossible z hz hm hi (by decide) rows cols hc hd
      (base_rank_le2 _ (no_three_D h3))
  by_cases h1:HasMinor (rankB (base10 z)) 1
  · obtain ⟨rows,cols,hc,hd⟩:=h1
    exact chartOne_minor_impossible z hz hm hi (by decide) rows cols hc hd
      (base_rank_le1 _ (no_two_m01 h2) (no_two_m02 h2))
  · obtain ⟨rows,cols,hc,hd⟩:=has_zero_minor (rankB (base10 z))
    exact chartOne_minor_impossible z hz hm hi (by decide) rows cols hc hd
      (base_rank0 _ (no_one_zero h1))

#print axioms chartOne_impossible
end
end MultiplicationBudget.BReflection.QuarterRank
