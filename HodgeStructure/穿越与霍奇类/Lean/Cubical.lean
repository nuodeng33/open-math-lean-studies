import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option autoImplicit false
open scoped unitInterval
open Finset
noncomputable section
namespace Cubical

/-! A direct proof of the cubical intermediate value theorem.  Discrete
cochains take values in Z/2, so a codimension-two face cancels with
its copy in the opposite order. No external triangulation is used. -/

abbrev Parity := ZMod 2
abbrev Lattice (ι : Type) := ι → ℕ
abbrev Face (ι : Type) := Finset ι → Lattice ι → Parity
variable {ι : Type} [DecidableEq ι]

def step (x : Lattice ι) (i : ι) (n : ℕ) : Lattice ι :=
  fun j => if j = i then x j + n else x j

@[simp] theorem here (x : Lattice ι) (i : ι) (n : ℕ) :
    step x i n i = x i + n := ite_eq_left rfl

theorem away (x : Lattice ι) {i j : ι} (h : j ≠ i) (n : ℕ) :
    step x i n j = x j := ite_eq_right h

@[simp] theorem no_step (x : Lattice ι) (i : ι) : step x i 0 = x := by
  funext j; simp [step]

theorem twice (x : Lattice ι) (i : ι) (n m : ℕ) :
    step (step x i n) i m = step x i (n+m) := by
  funext j; by_cases h : j = i <;> simp [step,h,add_assoc]

theorem commute (x : Lattice ι) (i j : ι) (n m : ℕ) :
    step (step x i n) j m = step (step x j m) i n := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp only [step,hi,hj] <;>
    split_ifs <;> omega

def diff (i : ι) (f : Lattice ι → Parity) (x : Lattice ι) := f (step x i 1) - f x

def boundary (f : Face ι) (S : Finset ι) (x : Lattice ι) :=
  ∑ i ∈ S, diff i (f (S.erase i)) x

theorem dd (f : Face ι) (S : Finset ι) (x : Lattice ι) :
    boundary (boundary f) S x = 0 := by
  simp only [boundary,diff,←sum_sub_distrib]
  rw [sum_sigma']
  refine sum_involution (fun a _ => ⟨a.2,a.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    simp only
    rw [erase_right_comm (s := S) (a := j) (b := i),commute x j i]
    have hd (x y z w : Parity) : (x-y-(z-w)) = (x-z-(y-w)) := by abel
    rw [hd]; exact CharTwo.add_self_eq_zero _
  · rintro ⟨i,j⟩ h _
    have hne := (mem_erase.mp (mem_sigma.mp h).2).1
    intro e
    exact hne (congrArg Sigma.fst e)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_sigma.mp h
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact mem_sigma.mpr ⟨hj,mem_erase.mpr ⟨Ne.symm hne,hi⟩⟩
  · intros; rfl

def score (b : ι → Lattice ι → Parity) : List ι → Face ι
  | [] => fun _ _ => 1
  | i :: is => boundary (fun S x => b i x * score b is S x)

theorem closed (b : ι → Lattice ι → Parity) (l : List ι) (S : Finset ι) (x : Lattice ι) :
    boundary (score b l) S x = 0 := by
  cases l with
  | nil => simp [boundary,diff,score]
  | cons i is => rw [score]; exact dd _ S x

def Within (S : Finset ι) (x y : Lattice ι) : Prop :=
  ∀ k, x k ≤ y k ∧ y k ≤ x k + (if k ∈ S then 1 else 0)

theorem extend {S : Finset ι} {i : ι} (hi : i ∈ S) {x y : Lattice ι}
    {n : ℕ} (hn : n ≤ 1) (h : Within (S.erase i) (step x i n) y) : Within S x y := by
  intro k
  have hq := h k
  by_cases he : k = i
  · subst k; simp only [here,notMem_erase,ite_false] at hq
    rw [ite_eq_left hi]; omega
  · simpa [mem_erase,he,step] using hq

theorem flat (b : ι → Lattice ι → Parity) (l : List ι) (S : Finset ι) (x : Lattice ι)
    (j : ι) (hj : j ∈ l) (c : Parity) (h : ∀ y, Within S x y → b j y = c) :
    score b l S x = 0 := by
  induction l generalizing S x with
  | nil => simp at hj
  | cons i l ih =>
    rw [score]
    rcases List.mem_cons.mp hj with he|hj
    · subst j
      calc
        _ = c * boundary (score b l) S x := by
          simp only [boundary, diff, Finset.mul_sum,mul_sub]
          refine sum_congr rfl (fun j hj => ?_)
          have hi (n : ℕ) (hn : n ≤ 1) : Within S x (step x j n) :=
            extend hj hn (fun k => ⟨le_rfl, Nat.le_add_right _ _⟩)
          rw [h _ (hi 1 le_rfl), h _ (by simpa using hi 0 (by decide))]
        _ = 0 := by rw [closed,mul_zero]
    · unfold boundary
      refine sum_eq_zero fun i hi => ?_
      have hp (n : ℕ) (hn : n ≤ 1) : score b l (S.erase i) (step x i n) = 0 :=
        ih _ _ hj (fun y hy => h y (extend hi hn hy))
      have hq := hp 0 (by decide)
      rw [no_step] at hq
      simp only [diff,hp 1 le_rfl,hq,mul_zero,sub_zero]

def total (N : ℕ) : List ι → (Lattice ι → Parity) → Lattice ι → Parity
  | [], f, x => f x
  | i :: l, f, x => ∑ n ∈ range N, total N l f (step x i n)

theorem total_shift (N : ℕ) (l : List ι) (f : Lattice ι → Parity)
    (x : Lattice ι) (i : ι) (m : ℕ) :
    total N l (fun y => f (step y i m)) x = total N l f (step x i m) := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    simp only [total]
    refine sum_congr rfl (fun n _ => ?_)
    rw [ih, commute]

theorem total_sub (N : ℕ) (l : List ι) (f g : Lattice ι → Parity) (x : Lattice ι) :
    total N l (fun y => f y - g y) x = total N l f x - total N l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih => simp only [total,ih,sum_sub_distrib]

theorem total_sum (N : ℕ) (l : List ι) (f : ι → Lattice ι → Parity)
    (S : Finset ι) (x : Lattice ι) :
    total N l (fun y => ∑ i ∈ S, f i y) x = ∑ i ∈ S, total N l (f i) x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih => simp only [total,ih]; rw [sum_comm]

theorem telescope (N : ℕ) (l : List ι) {i : ι} (hi : i ∈ l)
    (f : Lattice ι → Parity) (x : Lattice ι) :
    total N l (diff i f) x =
    total N (l.erase i) f (step x i N) - total N (l.erase i) f x := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j l ih =>
    by_cases he : j = i
    · subst j
      rw [List.erase_cons_head,total]
      have h : ∀ n, total N l (diff i f) (step x i n) =
          total N l f (step x i (n+1)) - total N l f (step x i n) := by
        intro n
        unfold diff
        rw [total_sub, total_shift, twice]
      simp_rw [h]
      simpa using sum_range_sub (fun n => total N l f (step x i n)) N
    · rw [List.erase_cons_tail (by simp [he]),total,total,total,← sum_sub_distrib]
      refine sum_congr rfl (fun n _ => ?_)
      rw [ih (by simpa [Ne.symm he] using hi), commute]

theorem total_on_slice (N : ℕ) (l : List ι) {i : ι} (hi : i ∉ l)
    (f g : Lattice ι → Parity) (x : Lattice ι)
    (h : ∀ y, y i = x i → f y = g y) :
    total N l f x = total N l g x := by
  induction l generalizing x with
  | nil => exact h _ rfl
  | cons j l ih =>
    have hj : i ≠ j := fun h => hi (List.mem_cons.mpr (.inl h))
    simp only [total]
    apply sum_congr rfl
    intro n _
    apply ih (fun h => hi (List.mem_cons_of_mem j h))
    intro y hy
    exact h y (hy.trans (away x hj n))

theorem total_null (N : ℕ) (l : List ι) (x : Lattice ι) :
    total N l (fun _ => 0) x = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih => simp [total,ih]

def Sides (N : ℕ) (b : ι → Lattice ι → Parity) : Prop :=
  ∀ i x, (x i = 0 → b i x = 0) ∧ (x i = N → b i x = 1)

theorem one (N : ℕ) (b : ι → Lattice ι → Parity) (hb : Sides N b)
    (l : List ι) (hl : l.Nodup) (x : Lattice ι) (hx : ∀ i ∈ l, x i = 0) :
    total N l (score b l l.toFinset) x = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have hi := (List.nodup_cons.mp hl).1
    have hx0 := hx i (List.mem_cons_self ..)
    let S := (i::l).toFinset
    let f (j : ι) (y : Lattice ι) := b i y * score b l (S.erase j) y
    change total N (i :: l) (fun y => ∑ j ∈ S, diff j (f j) y) x = 1
    rw [total_sum N (i::l) (fun j => diff j (f j)) S x]
    rw [sum_eq_single_of_mem i (by simp [S])]
    · rw [telescope N (i::l) (List.mem_cons_self ..),List.erase_cons_head]
      have hs : S.erase i = l.toFinset := by simp [S, hi]
      have hz : total N l (f i) x = 0 := by
        rw [total_on_slice N l hi (f i) (fun _ => 0) x
          (fun y hy => by simp only [f,(hb i y).1 (hy.trans hx0),zero_mul]),total_null]
      have ht : total N l (f i) (step x i N) =
          total N l (score b l l.toFinset) (step x i N) := by
        apply total_on_slice N l hi
        intro y hy
        have hN : y i = N := by simpa [hx0] using hy
        simp only [f,hs,(hb i y).2 hN,one_mul]
      rw [hz,sub_zero,ht]
      apply ih (List.nodup_cons.mp hl).2
      intro j hj
      have hne : j ≠ i := by rintro rfl; contradiction
      rw [away _ hne,hx j (List.mem_cons_of_mem _ hj)]
    · intro j hj hne
      have hj' : j ∈ i :: l := List.mem_toFinset.mp hj
      have hjl : j ∈ l := (List.mem_cons.mp hj').resolve_left hne
      have hv (y : Lattice ι) (h : y j = 0 ∨ y j = N) :
          total N ((i::l).erase j) (f j) y = 0 := by
        rw [total_on_slice N _ (hl.not_mem_erase (a := j)) (f j) (fun _ => 0) y ?_,
          total_null]
        intro z hz
        have hl' : score b l (S.erase j) z = 0 := by
          apply flat b l _ _ _ hjl (b j y)
          intro w hw
          have hq := hw j
          simp only [notMem_erase,ite_false, Nat.add_zero] at hq
          have he : w j = y j := (le_antisymm hq.2 hq.1).trans hz
          rcases h with h|h
          · rw [(hb j w).1 (he.trans h),(hb j y).1 h]
          · rw [(hb j w).2 (he.trans h),(hb j y).2 h]
        simp [f,hl']
      rw [telescope _ _ hj', hv _ (.inr (by simp [hx j hj'])), hv _ (.inl (hx j hj')),
        sub_zero]

theorem some_nonzero (N : ℕ) (l : List ι) (f : Lattice ι → Parity) (x : Lattice ι)
    (h : total N l f x ≠ 0) : ∃ y, f y ≠ 0 := by
  induction l generalizing x with
  | nil => exact ⟨x,h⟩
  | cons j l ih =>
    rw [total] at h
    obtain ⟨n,_,hn⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ih _ hn

/-- In one and the same unit cube every component varies. -/
theorem grid [Fintype ι] (N : ℕ) (b : ι → Lattice ι → Parity) (hb : Sides N b) :
    ∃ x : Lattice ι, ∀ j : ι, ∀ c : Parity, ¬ ∀ y, Within univ x y → b j y = c := by
  let l := (univ : Finset ι).toList
  have h1 := one N b hb l (Finset.nodup_toList _) (fun _ => 0) (fun _ _ => rfl)
  obtain ⟨x,hx⟩ := some_nonzero _ _ _ _ (ne_of_eq_of_ne h1 one_ne_zero)
  refine ⟨x,fun j c hc => hx (flat b l _ _ j (by simp [l]) c ?_)⟩
  simpa [l] using hc

def point (n : ℕ) (x : Lattice ι) (i : ι) : I :=
  Set.projIcc 0 1 zero_le_one ((x i:ℝ)/(n+1))

theorem small [Fintype ι] (n : ℕ) (x y : Lattice ι) (h : Within univ x y) :
    dist (point n y) (point n x) ≤ 1/((n:ℝ)+1) := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  change dist ((point n y i):ℝ) ((point n x i):ℝ) ≤ _
  rw [Real.dist_eq]
  apply (Set.abs_projIcc_sub_projIcc (a := (0:ℝ)) (b := 1) zero_le_one).trans
  rw [←sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hq := h i
  simp only [mem_univ,ite_true] at hq
  have h₁ : (x i:ℝ) ≤ y i := by exact_mod_cast hq.1
  have h₂ : (y i:ℝ) ≤ (x i:ℝ)+1 := by exact_mod_cast hq.2
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith

omit [DecidableEq ι] in
theorem first (n : ℕ) (x : Lattice ι) (i : ι) (h : x i = 0) : point n x i = 0 := by
  unfold point
  rw [Set.projIcc_of_le_left zero_le_one (by simp [h])]
  rfl

omit [DecidableEq ι] in
theorem last (n : ℕ) (x : Lattice ι) (i : ι) (h : x i = n+1) : point n x i = 1 := by
  unfold point
  rw [Set.projIcc_of_right_le zero_le_one (by
    rw [h,Nat.cast_add,Nat.cast_one,div_self (by positivity)])]
  rfl

/-- Poincaré–Miranda on a cube indexed by any finite type. -/
theorem miranda [Fintype ι] (f : ι → (ι → I) → ℝ) (hf : ∀ i, Continuous (f i))
    (h₀ : ∀ i x, x i = 0 → f i x ≤ 0) (h₁ : ∀ i x, x i = 1 → 0 ≤ f i x) :
    ∃ x, ∀ i, f i x = 0 := by
  by_contra! hn
  let U (a : ι × Bool) : Set (ι → I) :=
    if a.2 then {x | 0 < f a.1 x} else {x | f a.1 x < 0}
  have hop : ∀ a, IsOpen (U a) := by
    rintro ⟨i,v⟩
    cases v
    · exact isOpen_lt (hf i) continuous_const
    · exact isOpen_lt continuous_const (hf i)
  have hcov : Set.univ ⊆ ⋃ a, U a := by
    intro x _
    obtain ⟨i,hi⟩ := hn x
    rcases lt_or_gt_of_ne hi with h|h
    · exact Set.mem_iUnion.mpr ⟨(i,false),h⟩
    · exact Set.mem_iUnion.mpr ⟨(i,true),h⟩
  obtain ⟨δ,hδ,hs⟩ := lebesgue_number_lemma_of_metric isCompact_univ hop hcov
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  let b (i : ι) (x : Lattice ι) : Parity :=
    if x i = 0 ∨ f i (point n x) < 0 then 0 else 1
  have hb : Sides (n+1) b := by
    intro i x
    constructor
    · intro h; simp [b,h]
    · intro h
      have ha := h₁ i _ (last n x i h)
      simp [b,h,not_lt.mpr ha]
  obtain ⟨x,hx⟩ := grid (n+1) b hb
  obtain ⟨⟨i,v⟩,hv⟩ := hs (point n x) (Set.mem_univ _)
  have hlocal (y) (hy : Within univ x y) : point n y ∈ U (i,v) :=
    hv (Metric.mem_ball.mpr ((small n x y hy).trans_lt hn))
  cases v
  · apply hx i 0
    intro y hy
    have ht : f i (point n y) < 0 := hlocal y hy
    simp [b,ht]
  · apply hx i 1
    intro y hy
    have ht : 0 < f i (point n y) := hlocal y hy
    have hne : y i ≠ 0 := fun h => (not_le.mpr ht) (h₀ i _ (first n y i h))
    simp [b,hne,not_lt.mpr ht.le]

end Cubical
