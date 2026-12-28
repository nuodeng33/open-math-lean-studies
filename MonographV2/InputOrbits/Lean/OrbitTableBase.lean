import OrbitBridge
import OrbitUpper
import OrbitZeroTable

/-! Compare exact-degree images only. The prefix may be chosen separately
for every target. No interval property is assumed for the sets of degrees. -/

namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000


abbrev Menu := ℕ → (r : ℕ) → Set (VectorAt r)
def double (j r : ℕ) : Set (VectorAt r) := attainable spaceA j r ∪ attainable spaceB j r
def single (j r : ℕ) : Set (VectorAt r) := attainable spaceS j r

def openDegrees (T : Menu) (j : ℕ) := {r | (interior (T j r)).Nonempty}
def denseDegrees (T : Menu) (j : ℕ) := {r | domain r ⊆ closure (T j r)}

def D (T : Menu) (j : ℕ) := sSup (openDegrees T j)
def d (T : Menu) (j : ℕ) := sSup (denseDegrees T j)

variable {r m j : ℕ} {V : Reg}

lemma double_zero (r : ℕ) :
    double 0 r = OrbitZero.image (fun p => OrbitZero.A p ∨ OrbitZero.B p) r := by
  rw [double,attainable_zero,attainable_zero,OrbitZero.image_union]
  rfl

lemma single_zero (r : ℕ) : single 0 r = OrbitZero.image OrbitZero.S r := by
  rw [single,attainable_zero]
  rfl

theorem double_zero_maxima :
    IsGreatest (openDegrees double 0) 6 ∧ IsGreatest (denseDegrees double 0) 4 := by
  simp only [openDegrees,denseDegrees,double_zero]
  exact ⟨OrbitZero.both_open_max,OrbitZero.both_dense_max⟩

theorem single_zero_maxima :
    IsGreatest (openDegrees single 0) 8 ∧ IsGreatest (denseDegrees single 0) 7 := by
  simp only [openDegrees,denseDegrees,single_zero]
  exact ⟨OrbitZero.single_open_max,OrbitZero.single_dense_max⟩

lemma bound_at_one (cap : bounded V m) (ht : (attainable V 1 r).Nonempty) :
    r ≤ 2*m := by
  obtain ⟨_,_,e,_,⟨q,hq,a,b,ha,rfl⟩,_⟩ := ht
  have h : q.natDegree = r := (linearAffine_deg a b ha q).symm.trans e
  exact h ▸ line.one_bound cap hq

lemma double_one_bound (ht : (double 1 r).Nonempty) : r ≤ 20 := by
  obtain ⟨v,h|h⟩ := ht
  · exact bound_at_one boundA ⟨v,h⟩
  exact bound_at_one boundB ⟨v,h⟩

lemma single_one_bound (ht : (single 1 r).Nonempty) : r ≤ 32 :=
  bound_at_one boundS ht

lemma attainable_pad (V : Reg) (h : j ≤ m) (r : ℕ) :
    attainable V j r ⊆ attainable V m r := by
  rintro _ ⟨p,hp,n,hq,rfl⟩
  exact ⟨p,hp,n,hq.pad h,rfl⟩

theorem extract_target {p : ℝ[X]} (h : domain r ⊆ attainable V j r)
    (hr : 0 < r) (hp : p.natDegree = r) : reach V j p := by
  have nz : p ≠ 0 := by intro e;rw [e,natDegree_zero] at hp;omega
  have v : vector r p ∈ domain r := by
    change p.coeff r ≠ 0
    rw [←hp]
    exact leadingCoeff_ne_zero.mpr nz
  obtain ⟨q,hq,_,run,eq⟩ := h v
  have e : q=p := by
    ext i
    by_cases hi : i ≤ r
    · exact congrFun eq ⟨i,by omega⟩
    rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega),
      coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]
  rwa [e] at run

structure Maxima (T : Menu) (x y k z : ℕ) : Prop where
  zero_open : IsGreatest (openDegrees T 0) x
  zero_dense : IsGreatest (denseDegrees T 0) y
  middle_exact : T 1 k = domain k
  one_open : IsGreatest (openDegrees T 1) k
  one_dense : IsGreatest (denseDegrees T 1) k
  two_open : IsGreatest (openDegrees T 2) z
  two_dense : IsGreatest (denseDegrees T 2) (d T 2)
  last_bounds : k ≤ d T 2 ∧ d T 2 ≤ z

theorem maxima_of_data (T : Menu) {x y k z : ℕ}
    (hz : IsGreatest (openDegrees T 0) x ∧ IsGreatest (denseDegrees T 0) y)
    (ex : T 1 k = domain k)
    (bd : ∀ {r}, (T 1 r).Nonempty → r ≤ k)
    (pad : domain k ⊆ T 2 k)
    (op : (interior (T 2 z)).Nonempty)
    (upper : ∀ {r}, z < r → interior (closure (T 2 r)) = ∅) :
    Maxima T x y k z := by
  have miss {r} (he : z < r) : ¬ domain r ⊆ closure (T 2 r) := by
    intro hs
    have hit := (domain_nonempty r).mono (interior_maximal hs (domain_open r))
    rw [upper he] at hit
    exact Set.not_nonempty_empty hit
  have dn : k ∈ denseDegrees T 2 := pad.trans subset_closure
  have low : (denseDegrees T 2).Nonempty := ⟨k,dn⟩
  have cap : denseDegrees T 2 ⊆ Set.Iic z := fun _ h => le_of_not_gt (fun e => miss e h)
  have last : IsGreatest (denseDegrees T 2) (d T 2) :=
    low.isGreatest_csSup ((Set.finite_Iic z).subset cap)
  refine ⟨hz.1,hz.2,ex,⟨?_,?_⟩,⟨?_,?_⟩,⟨op,?_⟩,last,last.2 dn,cap last.1⟩
  · change (interior (T 1 k)).Nonempty
    rw [ex,(domain_open k).interior_eq]
    exact domain_nonempty k
  · intro r h
    exact bd (Set.Nonempty.mono interior_subset h)
  · change domain k ⊆ closure (T 1 k)
    rw [ex]
    exact subset_closure
  · intro r h
    exact bd (closure_nonempty_iff.mp ((domain_nonempty r).mono h))
  intro r h
  by_contra! he
  have hit := Set.Nonempty.mono (interior_mono (subset_closure (s:=T 2 r))) h
  rw [upper he] at hit
  exact Set.not_nonempty_empty hit

#print axioms double_zero_maxima
#print axioms single_zero_maxima
#print axioms extract_target
#print axioms maxima_of_data

end
end MF25.FullOrbit
