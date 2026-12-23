module

public import LocalFlags.Main

@[expose] public section
namespace MultiplicationBudget.RecordedFlags
open CutRanks Variations Specialization LocalFlags ProjectiveSections Polynomial Finset
noncomputable section

variable {K : Type} [Field K] [CharZero K] {O B : ValuationSubring K}
  {P : Route K} {D E : Finset ℕ} {i j n r a b z : ℕ}

/-- Read each operand in its original slot. Every row below
a later cut is recorded over the same valuation ring. -/
def line (O : ValuationSubring K) (D : Finset ℕ) (f : K[X]) (a : ℕ) :=
  ∃ x : D, x.val = a ∧ Leading O (coordinates D f) x

def operands (P : Route K) (i : ℕ) (O : ValuationSubring K) (D : Finset ℕ) (a b : ℕ) :=
  line O D (P.f i) a ∧ line O D (P.g i) b

def reads (P : Route K) (i : ℕ) (O : ValuationSubring K) (D : Finset ℕ) (a b : ℕ) :=
  operands P i O D a b ∨ operands P i O D b a

omit [CharZero K] in
lemma line.member {f : K[X]} (h : line O D f a) : a ∈ D := by
  obtain ⟨x,rfl,_⟩ := h
  exact x.property

lemma line.still {S : Directions K} {f : K[X]} (h : line O D f a) (e : Above O S B)
    (fixed : Still S f) : line B D f a := by
  obtain ⟨x,rfl,hx⟩ := h
  exact ⟨x,rfl,e.leading (fun j => fixed.coeff j.val) hx⟩

lemma line.degree {f : K[X]} (h : line O D f a) (old : Record P i O D)
    (mem : f ∈ P.V i) : Degree O (normalize f a) a := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨_,tab,_⟩ := old
  exact tab.normalized mem hx

lemma operands.still (h : operands P j O D a b) (e : Above O (P.freeze ⊤ i) B)
    (lt : j < i) : operands P j B D a b := by
  have hf : Still (P.freeze ⊤ i) (P.f j) := fun _ hd =>
    ((P.freezes ⊤ j).mp (P.freeze_le ⊤ lt hd)).1.2
  have hg : Still (P.freeze ⊤ i) (P.g j) := fun _ hd =>
    ((P.freezes ⊤ j).mp (P.freeze_le ⊤ lt hd)).2
  exact ⟨h.1.still e hf,h.2.still e hg⟩

structure Preserves (P : Route K) (i : ℕ) (O B : ValuationSubring K) : Prop where
  tables : ∀ j ≤ i, ∀ D, Record P j O D → Record P j B D
  slots : ∀ j < i, ∀ D a b, operands P j O D a b → operands P j B D a b

theorem preserves (e : Above O (P.freeze ⊤ i) B) : Preserves P i O B := by
  refine ⟨?_,fun _ lt _ _ _ h => h.still e lt⟩
  rintro j le D ⟨w,tab,fixed⟩
  exact ⟨w,e.table tab (fixed.weaken (P.freeze_le ⊤ le)),fixed⟩

lemma Preserves.trans {C : ValuationSubring K} (h : Preserves P i O B)
    (l : Preserves P j B C) (le : i ≤ j) : Preserves P i O C :=
  ⟨fun k hk d t => l.tables k (hk.trans le) d (h.tables k hk d t),
    fun k hk d x y t => l.slots k (hk.trans_le le) d x y (h.slots k hk d x y t)⟩

end
end MultiplicationBudget.RecordedFlags
