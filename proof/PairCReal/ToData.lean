module

public import PairCReal.FromData

/-! PAIR-CHARTS. All true pairs give raw square coordinates, with arbitrary constants absorbed only in the common register. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data}
  {f g P D : ℝ[X]} {b c d e h j : ℝ}

lemma restore12 (h : f ∈ V p) (hf : Head 12 f) :
    ∃ u : Four, ∃ a : ℝ, f = factor p u + C a := by
  have hr := high_rep (cap_U p) h (by rw [hf.degree];decide) hf.monic (T_head p).monic
  obtain ⟨Y,hy,z,eq⟩ := splitRow hr
  obtain ⟨r,s,t,v,rfl⟩ := low_form hy
  refine ⟨![z,r,s-r*p 0,t-r*p 1],v,?_⟩
  rw [sub_eq_iff_eq_add.mp eq]
  simp [factor,operand,L,quart,shiftRows,smul_eq_C_mul]
  ring

lemma absorb (u v : Four) (p : Base) (a b : ℝ) :
    (factor p u+C a)*(factor p v+C b) - factor p u*factor p v ∈ V p := by
  have he := (V p).add_mem ((V p).add_mem (cMul b (factor_mem p u))
    (cMul a (factor_mem p v))) (const_mem (E_le_V p oneE) (a*b))
  rw [map_mul] at he
  convert he using 1
  ring

def decross (p : Base) (Q : Four) : Aux :=
  ![Q 0,Q 2-Q 1*p 2,Q 3-Q 1*p 3,0,0]

lemma sums_decross (p : Base) (Q : Four) : sums p (decross p Q) (Q 1) = Q := by
  ext i
  fin_cases i <;> simp [sums,decross]

lemma recorded (u v : Four) (p : Base) :
    ∃ y : Data, y.1 = p ∧ y ∈ raw ∧ factor p u * factor p v - completed y ∈ V p := by
  refine ⟨record p (decross p (u+v)) ((u+v) 1) (q p (u-v)),rfl,record_square ..,?_⟩
  have he := recovered_low p (decross p (u+v)) ((u+v) 1) (u-v)
  rw [sums_decross,(split p u v).1,(split p u v).2] at he
  exact he

theorem normalized_fits (h : Pair12 P D) (hp : Head 24 P) (hd : Head 8 D) :
    ∃ y, y ∈ raw ∧ Fits y P D := by
  obtain ⟨p,hD,f,hf,g,hg,hm,hn,hP⟩ := normalizedC h hp hd
  obtain ⟨u,a,rfl⟩ := restore12 hf hm
  obtain ⟨v,b,rfl⟩ := restore12 hg hn
  obtain ⟨y,rfl,hy,hf⟩ := recorded u v p
  refine ⟨y,hy,?_,hD⟩
  have hfg := (V y.1).add_mem ((V y.1).add_mem hP (absorb u v y.1 a b)) hf
  simpa using hfg

end
end MultiplicationBudget.PairCReal
