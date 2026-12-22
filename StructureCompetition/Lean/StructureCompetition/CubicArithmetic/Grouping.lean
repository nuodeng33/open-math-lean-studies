module

public import StructureCompetition.CubicArithmetic.IntegerRoots

/-! Group rational multiples of positive integer radicals by the product-square test. -/
@[expose] public section
namespace StructureCompetition.CubicArithmetic

open Filter Topology

namespace DyadicTest

abbrev Term := ℚ × ℕ

noncomputable def readQ (l : List Term) : ℝ :=
  (l.map fun a => (a.1:ℝ) * Real.sqrt (a.2:ℝ)).sum

def Grouped (l : List Term) : Prop :=
  (∀ a ∈ l, 0 < a.2) ∧ l.Pairwise (fun a b => ¬ IsSquare (a.2 * b.2))

def combine (q : ℚ) (r : ℕ) : List Term → List Term
  | [] => [(q,r)]
  | a :: l =>
    let k := Nat.sqrt (a.2*r)
    if k*k = a.2*r then (a.1 + q*(k:ℚ)/a.2, a.2) :: l
    else a :: combine q r l

def group (l : List Term) : List Term :=
  l.foldl (fun acc a => if a.1 = 0 ∨ a.2 = 0 then acc else combine a.1 a.2 acc) []

lemma representatives (q : ℚ) (r : ℕ) (l : List Term) (a : Term) (ha : a ∈ combine q r l) :
    a.2 = r ∨ ∃ b ∈ l, a.2 = b.2 := by
  induction l with
  | nil => simp [combine] at ha; exact Or.inl (by rw [ha])
  | cons b l ih =>
    simp only [combine] at ha
    split at ha
    · rcases List.mem_cons.mp ha with h|h
      · exact Or.inr ⟨b,List.mem_cons_self,by rw [h]⟩
      · exact Or.inr ⟨a,List.mem_cons_of_mem _ h,rfl⟩
    · rcases List.mem_cons.mp ha with rfl|h
      · exact Or.inr ⟨_,List.mem_cons_self,rfl⟩
      rcases ih h with h|⟨c,hc,e⟩
      · exact Or.inl h
      · exact Or.inr ⟨c,List.mem_cons_of_mem _ hc,e⟩

theorem combine_grouped {l : List Term} (hl : Grouped l) (q : ℚ) {r : ℕ} (hr : 0 < r) :
    Grouped (combine q r l) := by
  induction l with
  | nil => simp [Grouped,combine,hr]
  | cons a l ih =>
    simp only [Grouped,List.forall_mem_cons,List.pairwise_cons] at hl
    have h := ih ⟨hl.1.2,hl.2.2⟩
    simp only [combine]
    split
    · exact ⟨List.forall_mem_cons.mpr hl.1,List.pairwise_cons.mpr hl.2⟩
    next he =>
      refine ⟨List.forall_mem_cons.mpr ⟨hl.1.1,h.1⟩, List.pairwise_cons.mpr ⟨?_,h.2⟩⟩
      intro b hb
      rcases representatives q r l b hb with hbr|⟨c,hc,he'⟩
      · rw [hbr]
        exact mt (isqrt_test _ _).mpr he
      · rw [he']
        exact hl.2.1 c hc

theorem combine_read {l : List Term} (hl : Grouped l) (q : ℚ) (r : ℕ) :
    readQ (combine q r l) = readQ l + (q:ℝ) * Real.sqrt (r:ℝ) := by
  induction l with
  | nil => simp [readQ,combine]
  | cons a l ih =>
    have hv := hl.1 a List.mem_cons_self
    have h := ih ⟨fun b hb => hl.1 b (List.mem_cons_of_mem _ hb), (List.pairwise_cons.mp hl.2).2⟩
    simp only [combine]
    split
    next he =>
      have he' : ((a.2*r).sqrt:ℝ) = Real.sqrt (a.2:ℝ) * Real.sqrt (r:ℝ) := by
        rw [← Real.sqrt_mul (by positivity),← Nat.cast_mul,← he]
        rw [Nat.sqrt_eq,Nat.cast_mul,Real.sqrt_mul_self (by positivity)]
      have hsq := Real.sq_sqrt (x := (a.2:ℝ)) (by positivity)
      have ha : (a.2:ℝ) ≠ 0 := by positivity
      simp only [readQ,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_div,
        Rat.cast_mul,Rat.cast_natCast,he']
      field_simp
      linear_combination (q:ℝ) * Real.sqrt r * hsq
    next =>
      simp only [readQ,List.map_cons,List.sum_cons] at h ⊢
      rw [h,add_assoc]

theorem group_correct (l : List Term) : Grouped (group l) ∧ readQ (group l) = readQ l := by
  have step (u : List Term) (hu : Grouped u) :
      let a := l.foldl (fun acc a => if a.1 = 0 ∨ a.2 = 0 then acc else combine a.1 a.2 acc) u
      Grouped a ∧ readQ a = readQ u + readQ l := by
    induction l generalizing u with
    | nil => simpa [readQ] using hu
    | cons a l ih =>
      have he : readQ (a::l) = a.1 * Real.sqrt (a.2:ℝ) + readQ l := by simp [readQ]
      simp only [List.foldl_cons,he]
      split
      next h => rcases h with h|h <;> simpa [h] using ih u hu
      next h =>
        have hp : 0 < a.2 := Nat.pos_of_ne_zero (fun h' => h (Or.inr h'))
        obtain ⟨ht,hr⟩ := ih _ (combine_grouped hu a.1 hp)
        refine ⟨ht,?_⟩
        rw [hr,combine_read hu,add_assoc]
  have hh : readQ [] = 0 := rfl
  simpa only [group,hh,zero_add] using step [] (by simp [Grouped])

theorem zero_iff {l : List Term} (h : Grouped l) :
    readQ l = 0 ↔ ∀ a ∈ l, a.1 = 0 := by
  let r := fun i : Fin l.length => (l.get i).2
  have hd (i j : Fin l.length) (he : i ≠ j) : ¬ IsSquare (r j * r i) := by
    rcases lt_or_gt_of_ne he with hj|hj
    · rw [mul_comm]
      exact List.pairwise_iff_get.mp h.2 i j hj
    · exact List.pairwise_iff_get.mp h.2 j i hj
  have hi := classes_independent r (fun i => h.1 _ (List.get_mem _ i)) hd
  let c := fun i : Fin l.length => (l.get i).1
  have he : readQ l = ∑ i, c i • Real.sqrt (r i:ℝ) := by
    rw [← List.sum_ofFn]
    conv_lhs => rw [← List.ofFn_get l,readQ,List.map_ofFn]
    simp [c,r,Algebra.smul_def,Function.comp_def]
  rw [he]
  constructor
  · intro hz a ha
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact Fintype.linearIndependent_iff.mp hi c hz i
  · intro hh
    exact Finset.sum_eq_zero fun i _ => by rw [show c i = 0 from hh _ (List.get_mem _ i),zero_smul]

end DyadicTest

end StructureCompetition.CubicArithmetic
