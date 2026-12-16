import ParityChartPolyWords
import ParityPolyCells

/-! Blocking a fixed positive number of zero-amplitude pairs does not change
the closed weak forever survivor, not just its measure. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

namespace WeakBlocks
variable {ι : Type} [Fintype ι] (Q : WeakBlocks ι)

def weakBack (A : Set Plane) : Set Plane :=
  ⋃ m, Q.cell m ∩ Q.move m ⁻¹' A

theorem weakBack_sub (A : Set Plane) : Q.weakBack A ⊆ Q.box := by
  intro x hx
  obtain ⟨m,hm⟩ := mem_iUnion.mp hx
  exact Q.subset m hm.1

theorem weakBack_mono : Monotone Q.weakBack := by
  intro A B h x hx
  obtain ⟨m,hm⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨m,hm.1,h hm.2⟩

theorem weakBack_iter_sub {A : Set Plane} (hA : A ⊆ Q.box) (k : ℕ) :
    (Q.weakBack^[k]) A ⊆ Q.box := by
  cases k with
  | zero => exact hA
  | succ k => rw [Function.iterate_succ_apply']; exact Q.weakBack_sub _

theorem block_mem {A : Set Plane} (hA : A ⊆ Q.box) (k : ℕ) {x : Plane} :
    x ∈ (Q.weakBack^[k]) A ↔
      ∃ w : List ι, w.length=k ∧ x∈Q.wordCell w ∧
        projMap (Q.wordMat w).toContinuousLinearMap x ∈ A := by
  induction k generalizing x with
  | zero =>
    constructor
    · intro h
      exact ⟨[],rfl,hA h,by simpa [wordMat,projMap,projDen,projNum,hpoint] using h⟩
    · rintro ⟨w,hw,_,ha⟩
      obtain rfl := List.length_eq_zero_iff.mp hw
      simpa [wordMat,projMap,projDen,projNum,hpoint] using ha
  | succ k IH =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro h
      obtain ⟨m,hm⟩ := mem_iUnion.mp h
      obtain ⟨w,hw,hx,hy⟩ := IH.mp hm.2
      have hz : x∈Q.wordCell (m::w) := ⟨hm.1,hx⟩
      refine ⟨m::w,by simp [hw],hz,?_⟩
      rwa [Q.wordMat_map_cons _ _ hz]
    · rintro ⟨w,hw,hx,hy⟩
      cases w with
      | nil => simp at hw
      | cons m w =>
        rw [Q.wordMat_map_cons _ _ hx] at hy
        exact mem_iUnion.mpr ⟨m,hx.1,IH.mpr ⟨w,Nat.succ.inj hw,hx.2,hy⟩⟩

theorem folded_back {A : Set Plane} (hA : A⊆Q.box) (k : ℕ) :
    PolySize.back (Q.folded k) A=(Q.weakBack^[k]) A := by
  ext x
  rw [Q.block_mem hA,PolySize.back,Set.mem_iUnion]
  constructor
  · rintro ⟨w,hx,hy⟩
    exact ⟨List.ofFn w,List.length_ofFn,hx,hy⟩
  · rintro ⟨w,hw,hx,hy⟩
    subst k
    refine ⟨w.get,?_⟩
    change x∈Q.wordCell (List.ofFn w.get) ∧
      projMap (Q.wordMat (List.ofFn w.get)).toContinuousLinearMap x∈A
    simpa using And.intro hx hy

theorem finite_folded (k n : ℕ) :
    PolySize.finite (Q.folded k) n=(Q.weakBack^[k*n]) Q.box := by
  induction n with
  | zero => simp [PolySize.finite,folded]
  | succ n IH =>
    rw [PolySize.finite, Q.folded_back (PolySize.finite_sub (Q.folded k) n),IH,Nat.mul_succ]
    rw [Nat.add_comm,Function.iterate_add_apply]

theorem weakIter_antitone : Antitone (fun n => (Q.weakBack^[n]) Q.box) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Function.iterate_succ_apply]
  exact (Q.weakBack_mono.iterate _ ) (Q.weakBack_sub _)

theorem forever_folded {k : ℕ} (hk : 0<k) :
    PolySize.forever (Q.folded k)=⋂ n, (Q.weakBack^[n]) Q.box := by
  ext x
  simp only [PolySize.forever,mem_iInter,finite_folded]
  refine ⟨fun hx n => ?_,fun hx n => hx (k*n)⟩
  exact Q.weakIter_antitone (Nat.le_mul_of_pos_left n hk) (hx n)

#print axioms WeakBlocks.folded_back
#print axioms WeakBlocks.forever_folded

end WeakBlocks


end MAIS.CoinLine.ParityChart
