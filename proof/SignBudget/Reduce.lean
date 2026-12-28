module

public import SignBudget.Critical

@[expose] public section

set_option autoImplicit false
open scoped Polynomial Matrix
noncomputable section
namespace SignBudget.Pencil

abbrev Word (r : ℕ) := Fin r →₀ ℕ
abbrev Square (d r : ℕ) (R : Type) := Matrix (Grid d r) (Grid d r) R

variable {r d : ℕ} {R : Type} [CommRing R]

def code (b : Grid d r) : Word r := Finsupp.equivFunOnFinite.symm fun i => (b i).val

@[simp] theorem code_apply (b : Grid d r) (i : Fin r) : code b i = (b i).val := rfl

def unitWord (i : Fin r) (d : ℕ) : Word r := Finsupp.single i d

theorem unit_degree (i : Fin r) (d : ℕ) : (unitWord i d).degree = d :=
  Finsupp.degree_single _ _

def monomialValue (z : Fin r → R) (a : Word r) : R := ∏ i, z i ^ a i

@[simp] theorem value_add (z : Fin r → R) (a b : Word r) :
    monomialValue z (a+b) = monomialValue z a * monomialValue z b := by
  simp [monomialValue,pow_add,Finset.prod_mul_distrib]

@[simp] theorem value_unit (z : Fin r → R) (i : Fin r) (k : ℕ) :
    monomialValue z (unitWord i k) = z i ^ k := by
  simp [monomialValue,unitWord,Finsupp.single_apply]

/-- Support of the relations X_i^d = sum_a w(i,a) X^a. -/
structure Rules (d r : ℕ) where
  support : Fin r → Finset (Word r)
  small : ∀ i a, a ∈ support i → a.degree < d

namespace Rules

variable (P : Rules d r) (w : Fin r → Word r → R)

def outside (d : ℕ) (a : Word r) := Finset.univ.filter fun i => d ≤ a i

def inside (a : Word r) (ha : ¬(outside d a).Nonempty) : Grid d r :=
  fun i => ⟨a i,by
    by_contra! h
    exact ha ⟨i,by simp [outside,h]⟩⟩

theorem pick_le {a : Word r} (ha : (outside d a).Nonempty) :
    unitWord ((outside d a).min' ha) d ≤ a :=
  Finsupp.single_le_iff.mpr (Finset.mem_filter.mp (Finset.min'_mem _ ha)).2

theorem decrease {a : Word r} {i : Fin r} (hi : unitWord i d ≤ a)
    (u : ↥(P.support i)) :
    (a - unitWord i d + u.val).degree < a.degree := by
  have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hi)
  rw [map_add,unit_degree] at h
  rw [map_add]
  have hv := P.small i u u.property
  omega

/-- Normal form by reducing the first offending index. All recursive
calls have strictly smaller total degree. -/
def nf (a : Word r) : Grid d r → R :=
  if h : (outside d a).Nonempty then
    let i := (outside d a).min' h
    ∑ u : ↥(P.support i), w i u.val • nf (a - unitWord i d + u.val)
  else Pi.single (inside a h) 1
termination_by a.degree
decreasing_by exact P.decrease (pick_le h) u

theorem nf_small (b : Grid d r) : P.nf w (code b) = Pi.single b 1 := by
  have hb : ¬(outside d (code b)).Nonempty := by
    rintro ⟨i,hi⟩
    exact (b i).isLt.not_ge (Finset.mem_filter.mp hi).2
  rw [nf,dite_eq_right hb]
  rfl

/-- The normal form can be computed by reducing any offending index.
The two one-step reductions agree after a second reduction because
their left sides are powers of distinct variables. -/
theorem nf_any (a : Word r) (i : Fin r) (hi : unitWord i d ≤ a) :
    P.nf w a =
    ∑ u : ↥(P.support i), w i u.val • P.nf w (a - unitWord i d + u.val) := by
  induction a using (measure (fun a : Word r => a.degree)).wf.induction generalizing i with
  | h a ih =>
    have ha : (outside d a).Nonempty :=
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finsupp.single_le_iff.mp hi⟩⟩
    let j := (outside d a).min' ha
    have hj : unitWord j d ≤ a := pick_le ha
    rw [nf,dite_eq_left ha]
    change (∑ v : ↥(P.support j), w j v.val • P.nf w (a - unitWord j d + v.val)) = _
    by_cases same : i = j
    · subst i
      rfl
    have hboth : unitWord i d + unitWord j d ≤ a := by
      intro l
      by_cases eq : l = i
      · subst l
        simpa [unitWord,Finsupp.single_apply,same] using (hi i)
      · simpa [unitWord,Finsupp.single_apply,eq] using hj l
    have hj' : unitWord i d ≤ a - unitWord j d := by
      intro l
      have h := hboth l
      rw [add_apply] at h
      rw [Finsupp.tsub_apply]
      omega
    have hi' : unitWord j d ≤ a - unitWord i d := by
      intro l
      have h := hboth l
      rw [add_apply] at h
      rw [Finsupp.tsub_apply]
      omega
    have swap {a b : Word r} (h : b ≤ a) (v : Word r) :
        a + v - b = a - b + v := by
      ext l
      have := h l
      simp only [Finsupp.tsub_apply,add_apply]
      omega
    calc
      _ = ∑ v : ↥(P.support j), ∑ u : ↥(P.support i), w j v.val • w i u.val •
          P.nf w (a - (unitWord i d + unitWord j d) + v.val + u.val) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ih _ (P.decrease hj v) i (hj'.trans le_self_add),Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [swap hj',tsub_tsub,add_comm (unitWord j d)]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [ih _ (P.decrease hi u) j (hi'.trans le_self_add),Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [swap hi',tsub_tsub,add_right_comm _ u.val v.val, smul_comm (w j v.val)]

end Rules
end SignBudget.Pencil
