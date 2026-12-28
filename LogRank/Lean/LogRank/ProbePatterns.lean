module

public import LogRank.ProbeRank

/-! A test containing words whose i-th coordinate takes h values
pays for all 2^h assignments on those values. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts.Probes

open Finset Address Selector
variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J]
  {n q s d m r : ℕ}
scoped instance decEqPoint (a b : ℕ) : DecidableEq (Point a b) := inferInstance

variable {H : K → Finset (J ⊕ Point n q)}

def bag (H : K → Finset (J ⊕ Point n q)) (k : K) (b : Bool) :=
  univ.filter fun w : Word n q => Sum.inr (node b w) ∈ H k

def symbols (H : K → Finset (J ⊕ Point n q)) (k : K) (b : Bool) (i : Fin n) :=
  (bag H k b).image (fun w => w i)

omit [Fintype J] in
theorem projected (H : K → Finset (J ⊕ Point n q)) (k : K) (b : Bool) (i : Fin n) :
    2^(symbols H k b i).card ≤ (bitMatrix (matchesAt (addr graph) H)).rank := by
  let U := symbols H k b i
  let z := fun (f : ↥U → Bool) (a : Fin q) => if h : a ∈ U then f ⟨a,h⟩ else false
  let u := fun (f : ↥U → Bool) => probe (q := q) b i (z f)
  have hi : Function.Injective (signature H graph k ∘ u) := by
    intro f g he
    funext a
    obtain ⟨w,hw,hv⟩ := mem_image.mp a.property
    have ha : Sum.inr (node b w) ∈ H k := (mem_filter.mp hw).2
    have h := congrFun he ⟨node b w,ha⟩
    change graph (node b w) (probe b i (z f)) = graph (node b w) (probe b i (z g)) at h
    rw [answer,answer,hv] at h
    simpa [z,a.property] using h
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,U] using patterns k u hi

omit [Fintype K] [Fintype J] in
theorem box (H : K → Finset (J ⊕ Point n q)) (k : K) (b : Bool)
    (hs : ∀ i, (symbols H k b i).card ≤ s) :
    (bag H k b).card ≤ s^n := by
  let e := fun i => Classical.choice (Function.Embedding.nonempty_of_card_le
    (α := ↥(symbols H k b i)) (β := Fin s) (by simpa using hs i))
  let u := fun w : ↥(bag H k b) => fun i => e i ⟨w.val i,mem_image_of_mem _ w.property⟩
  have hu : Function.Injective u := by
    intro v w h
    exact Subtype.ext (funext fun i => congrArg Subtype.val ((e i).injective (congrFun h i)))
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective u hu

omit [Fintype J] in
theorem capacity (hm : (bitMatrix (matchesAt (addr graph) H)).rank < 2^(s+1))
    (k : K) (b : Bool) : (bag H k b).card ≤ s^n := by
  apply box
  intro i
  exact Nat.le_of_lt_succ (Nat.lt_of_not_ge fun he =>
    ((projected H k b i).trans_lt hm).not_ge (Nat.pow_le_pow_right (by decide) he))

end LogRank.Contexts.Probes
