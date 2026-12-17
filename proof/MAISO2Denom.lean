module

public import O2PalomarNumerals

public import MAISO2Rational

@[expose] public section

/-! The full denominator-J simplex grid, with an explicit rational
embedding. Floor each coordinate, then add all leftover ticks to one
profile. This is enough for the paper's 2P/J mesh. -/
open Set MAIS.O2.Sparse
open scoped BigOperators Classical
namespace MAIS.O2.Radius
noncomputable section

variable {P : Type} [Fintype P] {J : ℕ}

abbrev Grid (P : Type) [Fintype P] (J : ℕ) :=
  {g : P → Fin (J+1) // (∑ j, (g j).val) = J}

def hGrid (P : Type) [Fintype P] (J : ℕ) :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  (2:ℝ)*Fintype.card P/J

theorem embedGridMemPalomar (hJ : 0 < J) (g : Grid P J) :
    (fun j => (g.val j).val/(J:ℝ)) ∈ stdSimplex ℝ P ∧
    Rational (fun j => (g.val j).val/(J:ℝ)) := by
  refine ⟨⟨fun j => by positivity,?_⟩,fun j => ⟨(g.val j).val/(J:ℚ),by simp⟩⟩
  rw [← Finset.sum_div,← Nat.cast_sum,g.property]
  exact div_self (by positivity)

def embedGrid (hJ : 0 < J) (g : Grid P J) : tasks P :=
  ⟨fun j => (g.val j).val/(J:ℝ), embedGridMemPalomar hJ g⟩

theorem mesh_grid [Nonempty P] (hJ : 0 < J) (t : tasks P) :
    ∃ g : Grid P J, (∑ j, |t.val j - (embedGrid hJ g).val j|) ≤ hGrid P J := by
  let f := fun i => ⌊(J:ℝ)*t.val i⌋₊
  let z := ∑ i, f i
  have h0 (i : P) : 0 ≤ (J:ℝ)*t.val i := mul_nonneg (Nat.cast_nonneg _) (t.property.1.1 i)
  have h1 (i : P) : (f i:ℝ) ≤ (J:ℝ)*t.val i := Nat.floor_le (h0 i)
  have hq := t.property.1.2
  have hz : (z:ℝ) ≤ J := by
    simpa [z,← Finset.mul_sum,hq] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h1 i)
  have hn : z ≤ J := by exact_mod_cast hz
  let a := Classical.arbitrary P
  let k : P → ℕ := fun i => if i=a then J-z else 0
  let m := fun i => f i+k i
  have hm : ∑ i, m i = J := by
    simp only [m,Finset.sum_add_distrib,k,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact Nat.add_sub_of_le hn
  have hle (i : P) : m i < J+1 := Nat.lt_succ_of_le (hm ▸
    Finset.single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let g : Grid P J := ⟨fun i => ⟨m i,hle i⟩,hm⟩
  have h2 (i : P) : (J:ℝ)*t.val i-(f i:ℝ) ≤ 1 := by
    linarith [show (J:ℝ)*t.val i < (f i:ℝ)+1 from Nat.lt_floor_add_one _]
  have h3 : (∑ i, ((J:ℝ)*t.val i-(f i:ℝ))) ≤ Fintype.card P := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h2 i)
  have h4 : (∑ i, (k i:ℝ)) = ∑ i, ((J:ℝ)*t.val i-(f i:ℝ)) := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,hq,mul_one,←Nat.cast_sum,←Nat.cast_sum]
    have he : z+(∑ i,k i) = J := by simpa [m,z,Finset.sum_add_distrib] using hm
    change _ = _ - (z:ℝ)
    rw [eq_sub_iff_add_eq,add_comm,←Nat.cast_add,he]
  refine ⟨g,?_⟩
  have hd : 0 < (J:ℝ) := by positivity
  rw [hGrid,le_div_iff₀ hd,Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum (g:=fun i => ((J:ℝ)*t.val i-(f i:ℝ)) + (k i:ℝ)) ?_) ?_
  · intro i _
    change |t.val i - (m i:ℝ)/J| * J ≤ _
    nth_rw 2 [←abs_of_pos hd]
    rw [←abs_mul,sub_mul,div_mul_cancel₀ _ hd.ne',
      mul_comm (t.val i),abs_le]
    simp only [m,Nat.cast_add]
    constructor <;> linarith [h1 i,Nat.cast_nonneg (α:=ℝ) (k i)]
  · rw [Finset.sum_add_distrib,h4]
    linarith

#print axioms mesh_grid

end
end MAIS.O2.Radius
