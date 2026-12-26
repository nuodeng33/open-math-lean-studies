module

public import RankCompetition.NR01.ShadowPropagation

/-!
# A linear lower bound when both lifts are simple and fully projected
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


include F in
theorem joint_linear (hn : 35 ≤ n) : n+2 ≤ 2*r := by
  by_contra! h
  by_cases h1 : r ≤ d+1
  · have := F.overlap_one h1
    omega
  by_cases h2 : r ≤ (r+1-d)+1
  · have := F.dual.overlap_one h2
    omega
  exact F.joint_impossible hn (by omega) (by omega)

end Joint

variable {r d : ℕ} [NeZero n]

theorem complementary_linear (p : Pair n r) (hn : 35 ≤ n)
    (hd : 1 ≤ d) (hu : d ≤ r)
    (ha : Regular p.H d) (hb : Regular p.U (r+1-d)) : n+2 ≤ 2*r := by
  let F : Joint n r d := {
    size := by omega
    dim := hu
    pos := hd
    H := p.H
    U := fun i => p.U i.rev
    nonneg := p.h_nn
    row_nonneg := fun i => p.u_nn i.rev
    prod := fun i j => by rw [p.prod,← Gon.rev_entry,Fin.rev_rev]
    cols := ha
    rows := reverse_regular hb
  }
  exact F.joint_linear hn


theorem full_projection_linear (p : Pair n r) (hsize : 35 ≤ n)
    (hs : ∀ x : Points p.bigDir p.base, BasisSet p.bigDir (active x.val))
    (hv : Fintype.card (Points p.bigDir p.base) = n)
    (hs' : ∀ x : Points p.flip.dir p.flip.base, BasisSet p.flip.dir (active x.val))
    (hv' : Fintype.card (Points p.flip.dir p.flip.base) = n) : n+2 ≤ 2*r := by
  have hn : 3 ≤ n := by omega
  let d := finrank ℝ p.bigDir
  let e := finrank ℝ p.flip.dir
  have hsum : d+e = r+1 := by
    have := p.enlarged_dim hn
    have := p.big_dim hn
    have := p.flip.mass_dim hn
    unfold d e
    omega
  have hd : 1 ≤ d := by
    have h := dim_map p.space p.image
    rw [p.image_space,Gon.hull_dim hn] at h
    have := p.big_dim hn
    have := Submodule.finrank_mono p.subset_enlarged
    unfold d
    omega
  have he : 1 ≤ e := by
    have h := dim_map p.flip.space p.flip.image
    rw [p.flip.image_space,Gon.hull_dim hn] at h
    have := p.flip.mass_dim hn
    unfold e
    omega
  have ha : Regular p.H d := regular_of_full p hn le_rfl
    (fun i => ⟨(p.big_normalized hn _).mpr
      ⟨p.subset_enlarged (p.H_mem i),p.mass_H hn i⟩,p.h_nn i⟩) rfl hs hv
  have hb : Regular p.U e := regular_of_full (W := p.flip.dir) p.flip hn
    (fun _ hz => ⟨p.flip.subset_enlarged hz.1,hz.2⟩) (p.flip.H_feasible hn) rfl hs' hv'
  exact complementary_linear p hsize hd (by omega) ha (by rw [show r+1-d=e by omega];exact hb)

omit [NeZero n] in
theorem from_linear (hn : 35 ≤ n) (h : n+2 ≤ 2*r) : prediction n ≤ r := by
  let k := Nat.clog 2 n
  have hk : 5 < k := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num;omega)
  have h1 : 2^(k-1) < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
    (show k-1 < Nat.clog 2 n by change k-1 < k;omega)
  have hl (u : ℕ) (hu : 5 ≤ u) : 4*(u+1) ≤ 2^u := by
    induction u,hu using Nat.le_induction with
    | base => decide
    | succ u hu ih => rw [pow_succ];omega
  have h2 := hl (k-1) (by omega)
  change (if n ≤ 2^(k-1)+2^(k-2) then 2*k-1 else 2*k) ≤ r
  split <;> omega

/-- No divisibility or parity hypothesis at orders at least thirty-five. -/
theorem projected_lower (p : Pair n r) (hn : 35 ≤ n)
    (hs : ∀ x : Points p.bigDir p.base, BasisSet p.bigDir (active x.val))
    (hv : Fintype.card (Points p.bigDir p.base) = n)
    (hs' : ∀ x : Points p.flip.dir p.flip.base, BasisSet p.flip.dir (active x.val))
    (hv' : Fintype.card (Points p.flip.dir p.flip.base) = n) : prediction n ≤ r :=
  from_linear hn (full_projection_linear p hn hs hv hs' hv')

theorem hidden_or_nonsimple (p : Pair n r) (hn : 35 ≤ n) (hr : r < prediction n) :
    (∃ x : Points p.bigDir p.base, ¬ BasisSet p.bigDir (active x.val)) ∨
      n < Fintype.card (Points p.bigDir p.base) ∨
      (∃ x : Points p.flip.dir p.flip.base, ¬ BasisSet p.flip.dir (active x.val)) ∨
      n < Fintype.card (Points p.flip.dir p.flip.base) := by
  by_contra! h
  obtain ⟨e,_⟩ := p.big_reps (by omega)
  have hle : n ≤ Fintype.card (Points p.bigDir p.base) := by
    simpa using Fintype.card_le_of_embedding e
  exact hr.not_ge (projected_lower p hn h.1 (le_antisymm h.2.1 hle) h.2.2.1
    (le_antisymm h.2.2.2 (p.flip.count_le (by omega))))

end RankCompetition.NR01.Odd.Cubic
