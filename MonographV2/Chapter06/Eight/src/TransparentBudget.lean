import MainBudget
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.PackedBudget MF25.ChapterSix.PackedSupport
open MF25.ChapterSix.PackedShapes MF25.ChapterSix.LowColumns MF25.ChapterSix.MainBudget
def pairSum (v : ℕ×ℕ) := v.1+v.2
def first (D : Finset ℕ) (a b : ℕ) : List ℕ :=
  (D.val+(pairRows D a b).val.map pairSum).sort
def second (D : Finset ℕ) (a b : ℕ) : List ℕ :=
  0::1::((allPairs D a b).val.map pairSum).sort
theorem perFirst (D : Finset ℕ) (a b : ℕ) :
    (first D a b).Perm (rowDegrees D a b) := by
  apply Multiset.coe_eq_coe.mp
  simp only [first,rowDegrees,Multiset.sort_eq,←Multiset.coe_add,←Multiset.map_coe,Finset.coe_toList];rfl
theorem perSecond (D : Finset ℕ) (a b : ℕ) :
    (second D a b).Perm (degrees D a b) := by
  apply List.Perm.cons;apply List.Perm.cons
  apply Multiset.coe_eq_coe.mp
  simp only [Multiset.sort_eq,←Multiset.map_coe,Finset.coe_toList];rfl
def fee (R : List ℕ) (h u : ℕ) :=
  min R.length (u + 1 + (R.filter (fun i => decide (u < i))).length) - h
def finalFee (R S : List ℕ) (h start : ℕ) :=
  (R++S).foldr (fun u k => min (fee R h u) (min (fee S h u) k)) start
def fee56 (D : Finset ℕ) (a b z : ℕ) :=
  finalFee (first D a b) (second D a b) (D.card+1+(highRows D a b z).card) (best D a b z z)
theorem fee_eq {R S : List ℕ} (h : R.Perm S) (k u : ℕ) : fee R k u=fee S k u := by
  rw [fee,fee,h.length_eq,(h.filter _).length_eq]
theorem feq (D : Finset ℕ) (a b z : ℕ) : fee56 D a b z = charge D a b z := by
  unfold fee56 finalFee charge bounds
  let A := rowDegrees D a b
  let B := degrees D a b
  let h := D.card+1+(highRows D a b z).card
  have eq (u) : fee (first D a b) h u=packFee D a b z u := fee_eq (perFirst D a b) _ _
  have eq' (u) : fee (second D a b) h u=globalFee D a b z u := fee_eq (perSecond D a b) _ _
  change (first D a b++second D a b).foldr (fun u k => min (fee _ h u) (min (fee _ h u) k)) _ = _
  simp_rw [eq,eq']
  apply ((perFirst D a b).append (perSecond D a b)).foldr_eq'
  intros;simp only [min_assoc,min_left_comm,min_comm]
def cash : GateWord → ℕ
  | [] => 0
  | (a,b,z)::l => cash l+fee56 (gatePivots l) a b z
theorem cash_eq (l : GateWord) : cash l=total l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rcases x with ⟨a,b,z⟩;rw [cash,total,ih,feq]
theorem count_two {G : List ℕ} {i j : Fin G.length} (neq : i≠j) (eq : G.get i=G.get j) :
    2≤G.count (G.get i) := by
  induction G with
  | nil => exact Fin.elim0 i
  | cons a L ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => contradiction
      | succ j =>
        change a=L.get j at eq
        change 2≤(a::L).count a
        have hh := List.one_le_count_iff.mpr (eq ▸ List.get_mem L j)
        rw [List.count_cons_self];omega
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        change L.get i=a at eq
        change 2≤(a::L).count (L.get i)
        rw [eq,List.count_cons_self]
        have hh := List.one_le_count_iff.mpr (eq ▸ List.get_mem L i)
        omega
      | succ j =>
        have he : i≠j := fun hij => neq (hij ▸ rfl)
        have hh := ih he eq
        change 2≤(a::L).count (L.get i)
        rw [List.count_cons]; omega
def candidate (R : List ℕ) (z : ℕ) :=
  z∈R ∨ ∃ u∈R, z<u ∧ 2≤R.count u
instance (R : List ℕ) (z : ℕ) : Decidable (candidate R z) := by unfold candidate;infer_instance
theorem admit_shape {D : Finset ℕ} {a b z : ℕ} (hh : possible (degrees D a b) z) :
    candidate (second D a b) z := by
  have hp := perSecond D a b
  rcases hh with hh|⟨i,j,hij,eq,hi⟩
  · exact Or.inl (hp.mem_iff.mpr hh)
  let x := (degrees D a b).get i
  exact Or.inr ⟨x,hp.mem_iff.mpr (List.get_mem ..),hi, by
    rw [hp.count_eq x];exact count_two hij eq⟩
#print axioms cash_eq
#print axioms admit_shape
end MF25.ChapterSix.Table56
