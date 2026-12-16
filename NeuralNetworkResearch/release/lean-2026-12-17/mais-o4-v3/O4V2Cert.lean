import MAISO4Subdivision
/-! # Packed positive coefficients of degree fourteen
Reuse the kernel-checked guarded radix in the dense estimate. No evaluation
of a foreign file at a point is used by the proof. -/
open scoped BigOperators Classical
namespace MAIS.O4.V2.Cert
noncomputable section
open MAIS.O4.Dense.Pack Finset
variable {x y z w : ℝ}

private def dec14 (i : ℕ) : Ex :=
  ⟨14 - (i%21 + (i/21)%21 + i/441),i%21,(i/21)%21,i/441⟩

private theorem dec14_eq (m : Ex) (h : m.deg = 14) : dec14 m.idx = m := by
  have hs := h
  unfold Ex.deg at hs
  have he : m.idx/21 = m.c + 21*m.d := by unfold Ex.idx;omega
  have hf : m.idx/441 = m.d := by unfold Ex.idx;omega
  have hb : m.idx%21 = m.b := by unfold Ex.idx;omega
  have hc : (m.idx/21)%21 = m.c := by rw [he]; omega
  rw [dec14,hb,hc,hf]
  cases m; simp [Ex.deg] at *; omega

private theorem bnd14 {m : Ex} (h : m.deg = 14) : m.idx < 8821 := by
  unfold Ex.deg at h
  unfold Ex.idx
  omega

private theorem read14 {α : Type} [Fintype α] (m : α → Ex) (c : α → ℕ)
    (h : ∀ j, (m j).deg = 14) :
    (∑ j, (c j : ℝ)*(m j).val x y z w) =
      ∑ k ∈ range 8821, (coeff m c k:ℝ)*(dec14 k).val x y z w := by
  simp only [coeff,Nat.cast_sum,apply_ite (Nat.cast (R := ℝ)),Nat.cast_zero,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    simp [mem_range,bnd14 (h i),dec14_eq _ (h i)]

theorem sound14 {P N : Tag} {s t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hp : Rep x y z w 14 P s) (hn : Rep x y z w 14 N t)
    (hc : passes P N = true) : t ≤ s := by
  obtain ⟨α,ia,m,c,h,k,l,r⟩ := hp
  obtain ⟨β,ib,n,f,h',k',l',r'⟩ := hn
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨⟨hc,hf⟩,hN⟩,hcmp⟩ := hc
  rw [l] at hc; rw [l'] at hf
  rw [r,r',read14 n f h',read14 m c h]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (by unfold Ex.val; positivity)
  apply Nat.cast_le.mpr
  obtain ⟨u,s,hu,_,hp⟩ := digits m c hc i
  obtain ⟨v,t,_,hv,hn⟩ := digits n f hf i
  exact nonneg_digit (mem_range.mp hi) hN hcmp (k.trans hp) (k'.trans hn) hu hv
    ((coeff_le n f i).trans hf)

def pick {α : Type} (i : Bool) (a b : α) := if i then b else a

theorem pick_repr {d : ℕ} {a b : Tag} {s t : ℝ} (i : Bool)
    (ha : Rep x y z w d a s) (hb : Rep x y z w d b t) :
    Rep x y z w d (pick i a b) (pick i s t) := by
  cases i
  · exact ha
  · exact hb

#print axioms sound14
end
end MAIS.O4.V2.Cert

