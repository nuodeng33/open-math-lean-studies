module

public import RankCompetition.NR01.ShadowCrossing

/-!
# The parity-free obstruction for fully projected lifts
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U V : Finset (Fin r)}

omit [NeZero n] in
theorem block_at (hd : r < 2*d) (i : Fin n) :
    ∃ U : Finset (Fin r), U.card = d+1 ∧ 3 ≤ (F.block U).card ∧ i ∈ F.block U := by
  by_contra! h
  have hle (s : Fin r) (hs : s ∈ (F.A i)ᶜ) :
      ((F.block (insert s (F.A i))).erase i).card ≤ 1 := by
    have hsize : (insert s (F.A i)).card = d+1 := by
      rw [card_insert_of_notMem (mem_compl.mp hs),F.cols.1]
    have hi : i ∈ F.block (insert s (F.A i)) := F.mem_block.mpr (subset_insert _ _)
    have := card_erase_add_one hi
    by_contra! hn
    exact h _ hsize (by omega) hi
  have he := (F.star_degree i).trans (sum_le_sum hle)
  rw [sum_const,smul_eq_mul,card_compl,F.cols.1,Fintype.card_fin] at he
  omega

omit [NeZero n] in
theorem two_common (hu : U.card = d+1) (hv : V.card = d+1)
    (hx : x ∈ F.block U) (hx' : x ∈ F.block V)
    (hy : y ∈ F.block U) (hy' : y ∈ F.block V) (hne : y ≠ x) : U = V := by
  obtain ⟨p,hpu,_,he⟩ := F.missing hu hx
  have hU : insert p (F.A x) = U := by rw [he,insert_erase hpu]
  have hpy : p ∈ F.A y := F.block_entry (by rw [hU];exact hy) hne
  have hsub := insert_subset (F.mem_block.mp hy' hpy) (F.mem_block.mp hx')
  rw [hU] at hsub
  exact eq_of_subset_of_card_le hsub (by rw [hu,hv])

theorem center_single (hc : Nat.Coprime 3 n) (hs : 2*(d+1) < n)
    (hu : U.card = d+1) (hv : V.card = d+1) (hvl : 3 ≤ (F.block V).card)
    (h' : F.block U = {x-1,x,x+1}) (hx' : x ∈ F.block V) : U = V := by
  have hx : x ∈ F.block U := by rw [h'];simp
  rcases F.route hc hs hv hvl hx' with hy|hy
  · apply F.two_common hu hv hx hx' (by rw [h'];simp) hy
    intro e
    have h := congrArg (· + 1) e
    rw [sub_add_cancel] at h
    exact (cyclic_step F.size x).1 h
  exact F.two_common hu hv hx hx' (by rw [h'];simp) hy (cyclic_step F.size x).1.symm

theorem window_unique (hc : Nat.Coprime 3 n) (hs : 2*(d+1) < n)
    (hu : U.card = d+1) (hv : V.card = d+1)
    (hul : 3 ≤ (F.block U).card) (hvl : 3 ≤ (F.block V).card)
    (hx : x ∈ F.block U) (hx' : x ∈ F.block V) : U = V := by
  obtain ⟨u,heu⟩ := F.consecutive_triple hc hs hu hul
  obtain ⟨v,hev⟩ := F.consecutive_triple hc hs hv hvl
  have ueq : u = x+1 ∨ u = x ∨ u = x-1 := by
    rw [heu,mem_insert,mem_insert,mem_singleton] at hx
    exact hx.imp (fun e => (congrArg (· + 1) e).trans (sub_add_cancel _ _) |>.symm)
      (Or.imp Eq.symm (fun e => (congrArg (· - 1) e).trans (add_sub_cancel_right _ _) |>.symm))
  have veq : v = x+1 ∨ v = x ∨ v = x-1 := by
    rw [hev,mem_insert,mem_insert,mem_singleton] at hx'
    exact hx'.imp (fun e => (congrArg (· + 1) e).trans (sub_add_cancel _ _) |>.symm)
      (Or.imp Eq.symm (fun e => (congrArg (· - 1) e).trans (add_sub_cancel_right _ _) |>.symm))
  by_cases h : u = v
  · subst v
    exact F.center_single hc hs hu hv hvl heu (by rw [hev];simp)
  by_cases h1 : u = x
  · subst u; exact F.center_single hc hs hu hv hvl heu hx'
  by_cases h2 : v = x
  · subst v; exact (F.center_single hc hs hv hu hul hev hx).symm
  by_contra ne
  rcases ueq with rfl|rfl|rfl <;> rcases veq with rfl|rfl|rfl
  · exact h rfl
  · exact h2 rfl
  · exact F.crossing_windows hc hs hu hv heu hev ne
  · exact h1 rfl
  · exact h1 rfl
  · exact h1 rfl
  · exact F.crossing_windows hc hs hv hu hev heu (Ne.symm ne)
  · exact h2 rfl
  exact h rfl

include F in
theorem strict_dimension (hc : Nat.Coprime 3 n) (hs : 2*(d+1) < n) : 2*d ≤ r := by
  by_contra! hd
  let Q := (univ : Finset (Fin r)).powersetCard (d+1) |>.filter
    (fun U => 3 ≤ (F.block U).card)
  have hmem (U : Finset (Fin r)) : U ∈ Q ↔ U.card = d+1 ∧ 3 ≤ (F.block U).card := by
    simp [Q]
  have he : Q.biUnion F.block = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨U,hu,hul,hx⟩ := F.block_at hd x
    exact mem_biUnion.mpr ⟨U,(hmem _).mpr ⟨hu,hul⟩,hx⟩
  have hdis : (↑Q : Set (Finset (Fin r))).PairwiseDisjoint F.block := by
    intro U hu V hv ne
    obtain ⟨hU,hul⟩ := (hmem _).mp hu
    obtain ⟨hV,hvl⟩ := (hmem _).mp hv
    exact disjoint_left.mpr fun _ hx hx' => ne (F.window_unique hc hs hU hV hul hvl hx hx')
  have hsz (U : Finset (Fin r)) (hu : U ∈ Q) : (F.block U).card = 3 := by
    obtain ⟨hU,hul⟩ := (hmem _).mp hu
    obtain ⟨z,hz⟩ := F.consecutive_triple hc hs hU hul
    apply le_antisymm _ hul
    rw [hz]
    exact (card_insert_le _ _).trans (by
      have h := card_insert_le z {z+1}
      rw [card_singleton] at h
      omega)
  have he' := congrArg Finset.card he
  rw [card_biUnion hdis,sum_congr rfl hsz,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at he'
  have h3 : 3 ∣ n := dvd_of_mul_left_eq Q.card he'
  exact (by decide : ¬ Nat.Coprime 3 3) (hc.of_dvd_right h3)

end Joint

end RankCompetition.NR01.Odd.Cubic
