module

public import RankCompetition.TR05.JetCircuitLaunch
public import RankCompetition.TR05.JetCircuitRobust

/-!
The cost of each receiver and the exact output dimension summed over all sources.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

namespace Layout
variable [Fintype I] {a b : ℕ} (L : Layout I)

def used (a b : ℕ) (j : I) := a*b - (a-L.size j)*(b-L.size j)

def burden (a b r : ℕ) (j : I) :=
  L.used a b j + (r-L.size j) + L.primary (L.main.symm j) +
    ∑ k, if L.marked k ∧ L.side k = j then L.second k else 0

def multiplicity (i : I) : ℕ := if L.extra i then 2 else 1

variable {L} (H : L.Valid a b r) {i j k : I}

theorem no_side (ht : L.main i = j) (hs : ¬∃ k, L.marked k ∧ L.side k = j) :
    L.burden a b r j = L.used a b j + (r-L.size j) + L.primary i := by
  have he (k) : ¬(L.marked k ∧ L.side k = j) := fun h => hs ⟨k,h⟩
  simp only [burden,ite_eq_right (he _),sum_const_zero,add_zero]
  rw [← ht,Equiv.symm_apply_apply]

include H in
theorem yes_side (ht : L.main i = j) (hm : L.marked k) (hs : L.side k = j) :
    L.burden a b r j = L.used a b j + (r-L.size j) + L.primary i + L.second k := by
  rw [burden,sum_eq_single_of_mem k (mem_univ k),ite_eq_left (And.intro hm hs),
    ← ht,Equiv.symm_apply_apply]
  intro p _ hne
  exact ite_eq_right (fun e => hne (H.unique p k e.1 hm (e.2.trans hs.symm)))

omit [Fintype I] in
theorem exact_width (j : I) :
    L.used a b j + (a-L.size j)*(b-L.size j) = a*b :=
  Nat.sub_add_cancel (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))

include H in
theorem single_total (hab : a ≤ b) (i : I) :
    L.used a b i + (r-L.size i) + L.primary i +
      (if L.marked i then L.second i else 0) =
    r + L.size i * (a+b-3) + L.multiplicity i := by
  have ha : L.size i ≤ a := by have := H.widths i;omega
  have hb : L.size i ≤ b := ha.trans hab
  have hr : L.size i ≤ r := (single_le_sum (f:=L.size) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq H.count
  have hs : L.primary i + (if L.marked i then L.second i else 0) + 2 * L.size i =
      L.size i * L.size i + L.multiplicity i := by
    obtain ⟨u,hu⟩ : ∃ u, L.s i=u+1 := ⟨L.s i-1,by have := H.core i;omega⟩
    by_cases hv : L.bypass i = true
    · simp [primary,second,size,multiplicity,marked,hv,H.noBoth i hv,hu];ring
    cases he : L.extra i <;> simp [primary,second,size,multiplicity,marked,hv,he,hu] <;> ring
  have hm : 0 < L.size i := by unfold size;have := H.core i;omega
  have hw := exact_width (L:=L) (a:=a) (b:=b) i
  have hd : 3 ≤ a+b := by
    have he : 0 < L.size (L.main i) := by unfold size;have := H.core (L.main i);omega
    have h := H.widths i
    omega
  have h₁ := congrArg (fun v => v*(b-L.size i)) (Nat.add_sub_of_le ha)
  have h₂ := congrArg (fun v => a*v) (Nat.add_sub_of_le hb)
  have h₃ := congrArg (fun v => L.size i*v) (Nat.add_sub_of_le hb)
  have h₄ := congrArg (fun v => L.size i*v) (show a+b-3+3=a+b by omega)
  nlinarith only [h₁,h₂,h₃,h₄,Nat.add_sub_of_le hr,hs,hw]
end Layout

end Circuit

end RankCompetition.TR05.Jet
