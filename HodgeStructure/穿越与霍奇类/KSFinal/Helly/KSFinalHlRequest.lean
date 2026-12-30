import KSFinalSfPrice

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

/-- Each request is an arbitrary set of admissible tests. -/
abbrev Ask (a : ℕ) := Value a → Prop

def Fits (R : ι→Ask a) (I : Finset ι) (t : Value a) :=
  Test t ∧ ∀ i∈I, R i t

def Shared (R : ι→Ask a) (I : Finset ι) := ∃ t, Fits R I t

def Local (R : ι→Ask a) (I : Finset ι) :=
  ∀ J ⊆ I, J.card≤max 2 a → Shared R J

def insists (P Q : Ask a) := ∀ t : Value a, Test t → P t → Q t

def Single (k : Key a) (b : Bool) : Ask a := fun t => t k=multiplier b

def Link (p k : Key a) (b : Bool) : Ask a := fun t => t p+t k=multiplier b

/-- A request is determined by the singletons and adjacent equalities
    saturated by all of its admissible tests. -/
def Locked (P : Ask a) :=
  ∀ t : Value a, Test t →
    (∀ k b, insists P (Single k b) → Single k b t) →
    (∀ p k b, Up p k → insists P (Link p k b) → Link p k b t) → P t

variable {R : ι→Ask a} {I J : Finset ι} {P Q : Ask a} {t : Value a}

theorem Fits.restrict (h : Fits R I t) (hj : J ⊆ I) : Fits R J t :=
  ⟨h.1,fun i hi => h.2 i (hj hi)⟩

/-- A consequence certified by at most n original requests. -/
def Forces (R : ι→Ask a) (I : Finset ι) (n : ℕ) (P : Ask a) :=
  ∃ J⊆I, J.card≤n ∧ ∀ t, Fits R J t → P t

variable {m n : ℕ}

theorem Forces.weaken (h : Forces R I n P) (hm : n≤m)
    (g : ∀ t, Test t → P t → Q t) : Forces R I m Q := by
  obtain ⟨J,hj,hc,he⟩ := h
  exact ⟨J,hj,hc.trans hm,fun t ht => g t ht.1 (he t ht)⟩

theorem Forces.pair (h : Forces R I n P) (g : Forces R I m Q) :
    Forces R I (n+m) (fun t => P t ∧ Q t) := by
  obtain ⟨J,hJ,hc,he⟩ := h
  obtain ⟨K,hK,hd,hf⟩ := g
  refine ⟨J∪K,Finset.union_subset hJ hK,(Finset.card_union_le _ _).trans (Nat.add_le_add hc hd),
    fun t ht => ?_⟩
  exact ⟨he t (ht.restrict Finset.subset_union_left),hf t (ht.restrict Finset.subset_union_right)⟩

theorem Forces.satisfy (h : Forces R I n P) (hl : Local R I) (hn : n≤max 2 a) :
    ∃ t, Test t ∧ P t := by
  obtain ⟨J,hJ,hc,he⟩ := h
  obtain ⟨t,ht⟩ := hl J hJ (hc.trans hn)
  exact ⟨t,ht.1,he t ht⟩

theorem force_one {i : ι} (hi : i∈I) (h : insists (R i) P) : Forces R I 1 P :=
  ⟨{i},Finset.singleton_subset_iff.mpr hi,by simp,
    fun t ht => h t ht.1 (ht.2 i (Finset.mem_singleton_self _))⟩

end Helly
end
end KSFinal
