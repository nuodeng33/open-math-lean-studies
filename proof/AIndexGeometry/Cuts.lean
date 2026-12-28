module

public import AIndexGeometry.Subdivision
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace MultiplicationBudget.AIndexGeometry
open Set Finset
noncomputable section

theorem exists_cut (S : Finset ℝ) {a b : ℝ} (hab : a<b) : ∃ c, a<c ∧ c<b ∧ c∉S := by
  by_contra! h
  have hs : Ioo a b ⊆ (S : Set ℝ) := fun x hx => h x hx.1 hx.2
  exact (Ioo_infinite hab) (S.finite_toSet.subset hs)

theorem finite_cuts (S : Finset ℝ) (a b : ℝ) (hab : a<b)
    (hS : ∀ x ∈ S, a<x ∧ x<b) :
    ∃ C : Finset ℝ, a∈C ∧ b∈C ∧ (∀ c∈C, a≤c ∧ c≤b ∧ c∉S) ∧
      ∀ x∈S, ∀ y∈S, x<y → ∃ c∈C, x<c ∧ c<y := by
  classical
  let pick (xy : ℝ × ℝ) : ℝ := if h : xy.1<xy.2 then (exists_cut S h).choose else a
  let C : Finset ℝ := insert a (insert b (((S.product S).filter fun xy => xy.1<xy.2).image pick))
  refine ⟨C,by simp [C],by simp [C],?_,?_⟩
  · intro c hc
    simp only [C,Finset.mem_insert,Finset.mem_image,Finset.mem_filter] at hc
    rcases hc with rfl|rfl|⟨⟨x,y⟩,⟨hmem,hxy⟩,rfl⟩
    · exact ⟨le_rfl,hab.le,fun hh => (lt_irrefl _ (hS _ hh).1)⟩
    · exact ⟨hab.le,le_rfl,fun hh => (lt_irrefl _ (hS _ hh).2)⟩
    · obtain ⟨hx,hy⟩ := Finset.mem_product.mp hmem
      have hp := (exists_cut S hxy).choose_spec
      dsimp [pick]
      rw [dite_eq_left hxy]
      exact ⟨(hS _ hx).1.le.trans hp.1.le,hp.2.1.le.trans (hS _ hy).2.le,hp.2.2⟩
  · intro x hx y hy hxy
    refine ⟨pick (x,y),?_,?_⟩
    · simp only [C,Finset.mem_insert,Finset.mem_image,Finset.mem_filter]
      exact Or.inr (Or.inr ⟨(x,y),⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩,rfl⟩)
    · dsimp [pick]; rw [dite_eq_left hxy]
      exact ⟨(exists_cut S hxy).choose_spec.1,(exists_cut S hxy).choose_spec.2.1⟩

theorem enumerate_cuts (C : Finset ℝ) (a b : ℝ) (hab : a<b) (ha : a∈C) (hb : b∈C)
    (hC : ∀ c∈C, a≤c ∧ c≤b) :
    ∃ n : ℕ, 0<n ∧ ∃ X : ℕ → ℝ,
      Monotone X ∧ X 0=a ∧ X n=b ∧ (∀ i, X i∈C) ∧
      (∀ c∈C, ∃ i≤n, X i=c) ∧ (∀ i<n, X i<X (i+1)) := by
  classical
  have hpos := card_pos.mpr (show C.Nonempty from ⟨a,ha⟩)
  have h2 : 2≤C.card := by
    have hs : {a,b} ⊆ C := by intro x hx; simp at hx; rcases hx with rfl|rfl; assumption; assumption
    have h := Finset.card_le_card hs
    simpa [hab.ne] using h
  let n := C.card-1
  let e := C.orderEmbOfFin rfl
  let X (i : ℕ) := e ⟨min i n,by dsimp [n]; omega⟩
  have hm : Monotone X := by
    intro i j hij
    apply e.monotone
    exact min_le_min_right n hij
  have hmem (i : ℕ) : X i∈C := C.orderEmbOfFin_mem rfl _
  have hsurj (c : ℝ) (hc : c∈C) : ∃ i≤n, X i=c := by
    have h : c∈Set.range e := by rw [Finset.range_orderEmbOfFin C rfl]; exact hc
    obtain ⟨i,hi⟩ := h
    have hin : i.val≤n := by dsimp [n]; omega
    refine ⟨i.val,hin,?_⟩
    change e ⟨min i.val n,_⟩=c
    rw [← hi]
    congr 1
    apply Fin.ext
    exact min_eq_left hin
  have h0 : X 0=a := by
    obtain ⟨i,hi,he⟩ := hsurj a ha
    have hlo := (hC _ (hmem 0)).1
    have hhi := hm (Nat.zero_le i)
    rw [he] at hhi
    exact le_antisymm hhi hlo
  have hn : X n=b := by
    obtain ⟨i,hi,he⟩ := hsurj b hb
    have hhi := (hC _ (hmem n)).2
    have hlo := hm hi
    rw [he] at hlo
    exact le_antisymm hhi hlo
  refine ⟨n,by dsimp [n];omega,X,hm,h0,hn,hmem,hsurj,?_⟩
  intro i hi
  apply e.strictMono
  change min i n<min (i+1) n
  rw [min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi)]
  omega

theorem interior_cell_exists (X : ℕ → ℝ) (n : ℕ) (x : ℝ)
    (h0 : X 0<x) (hn : x<X n) (havoid : ∀ i, x≠X i) :
    ∃ i<n, X i<x ∧ x<X (i+1) := by
  induction n with
  | zero => linarith
  | succ n ih =>
    by_cases h : x<X n
    · obtain ⟨i,hi,hx,hy⟩ := ih h
      exact ⟨i,by omega,hx,hy⟩
    · exact ⟨n,by omega,lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (havoid n)),hn⟩

theorem distinct_cells (X : ℕ → ℝ) (hX : Monotone X) {i j : ℕ} {x : ℝ}
    (hi : X i<x ∧ x<X (i+1)) (hj : X j<x ∧ x<X (j+1)) : i=j := by
  by_contra he
  rcases lt_or_gt_of_ne he with hn|hn
  · have h := hX (Nat.succ_le_of_lt hn)
    linarith [hi.2,hj.1]
  · have h := hX (Nat.succ_le_of_lt hn)
    linarith [hj.2,hi.1]

theorem avoiding_partition (S : Finset ℝ) (a b : ℝ) (hab : a<b)
    (hS : ∀ x∈S, a<x ∧ x<b) :
    ∃ n : ℕ, 0<n ∧ ∃ X : ℕ → ℝ,
      Monotone X ∧ X 0=a ∧ X n=b ∧ (∀ i, a≤X i ∧ X i≤b) ∧ (∀ i, X i∉S) ∧ (∀ i<n, X i<X (i+1)) ∧
      (∀ x∈S, ∃! i : ℕ, i<n ∧ X i<x ∧ x<X (i+1)) ∧
      ∀ i<n, ∀ x∈S, ∀ y∈S, X i<x → x<X (i+1) → X i<y → y<X (i+1) → x=y := by
  obtain ⟨C,ha,hb,hC,hsep⟩ := finite_cuts S a b hab hS
  obtain ⟨n,hn,X,hX,h0,he,hmem,hsurj,hstrict⟩ := enumerate_cuts C a b hab ha hb
    (fun c hc => ⟨(hC c hc).1,(hC c hc).2.1⟩)
  have hav (i : ℕ) : X i∉S := (hC _ (hmem i)).2.2
  refine ⟨n,hn,X,hX,h0,he,fun i => ⟨(hC _ (hmem i)).1,(hC _ (hmem i)).2.1⟩,hav,hstrict,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hxi,hix⟩ := interior_cell_exists X n x (h0 ▸ (hS x hx).1) (he ▸ (hS x hx).2)
      (fun j hj => hav j (hj ▸ hx))
    exact ⟨i,⟨hi,hxi,hix⟩,fun j hj => distinct_cells X hX ⟨hj.2.1,hj.2.2⟩ ⟨hxi,hix⟩⟩
  · intro i hi x hx y hy hxi hix hyi hiy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hxy|hyx
    · obtain ⟨c,hc,hxc,hcy⟩ := hsep x hx y hy hxy
      obtain ⟨j,hj,hr⟩ := hsurj c hc
      by_cases hij : j ≤ i
      · have hm := hX hij; rw [hr] at hm; linarith
      · have hm := hX (show i+1 ≤ j by omega); rw [hr] at hm; linarith
    · obtain ⟨c,hc,hyc,hcx⟩ := hsep y hy x hx hyx
      obtain ⟨j,hj,hr⟩ := hsurj c hc
      by_cases hij : j ≤ i
      · have hm := hX hij; rw [hr] at hm; linarith
      · have hm := hX (show i+1 ≤ j by omega); rw [hr] at hm; linarith
end
end MultiplicationBudget.AIndexGeometry
