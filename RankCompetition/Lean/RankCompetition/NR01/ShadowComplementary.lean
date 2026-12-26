module

public import RankCompetition.NR01.ShadowTiny
public import RankCompetition.NR01.ShadowFull

/-!
# The predicted bound for complementary simple support systems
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


omit [NeZero n] in
private theorem log_estimate {k : ℕ} (hk : 4 ≤ k) : 4*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

omit [NeZero n] in
private theorem large_size (hn : 11 ≤ n) (hr : r < prediction n) :
    2*r < n+2 := by
  by_cases h : n ≤ 16
  · have ht : ∀ m : Fin 17, 11 ≤ m.val → 2*(prediction m.val - 1) < m.val + 2 := by decide
    have := ht ⟨n,by omega⟩ hn
    change 2*(prediction n - 1) < n + 2 at this
    omega
  let k := Nat.clog 2 n
  have hk : 4 < k := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num;omega)
  have h1 : 2^(k-1) < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
    (show k-1 < Nat.clog 2 n by change k-1 < k;omega)
  have h2 := log_estimate (show 4 ≤ k-1 by omega)
  change r < (if n ≤ 2^(k-1)+2^(k-2) then 2*k-1 else 2*k) at hr
  split at hr <;> omega

omit [NeZero n] in
private theorem small_size (h3 : 3 ≤ n) (hn : n ≤ 10) (hc : Nat.Coprime 3 n)
    (hr : r < prediction n) : r < n ∧ r*r < 4*n ∧ 2*r < n+4 := by
  have h : ∀ m : Fin 11, 3 ≤ m.val → Nat.Coprime 3 m.val →
      prediction m.val - 1 < m.val ∧ (prediction m.val - 1) * (prediction m.val - 1) < 4*m.val ∧
      2*(prediction m.val - 1) < m.val+4 := by decide
  have hx : prediction n - 1 < n ∧ (prediction n - 1) * (prediction n - 1) < 4*n ∧
      2*(prediction n - 1) < n+4 := h ⟨n,by omega⟩ h3 hc
  have hle : r ≤ prediction n - 1 := by omega
  exact ⟨by omega,lt_of_le_of_lt (Nat.mul_le_mul hle hle) hx.2.1,by omega⟩

include F in
theorem full_lower (hc : Nat.Coprime 3 n) (hd : r < 2*d) : prediction n ≤ r := by
  by_contra! hr
  have h3 := F.size
  by_cases hn : 11 ≤ n
  · have h := large_size hn hr
    by_cases he : r ≤ d+1
    · have := F.overlap_one he
      omega
    exact hd.not_ge (F.strict_dimension hc (by omega))
  obtain ⟨h1,h2,h3'⟩ := small_size h3 (by omega) hc hr
  by_cases he : r ≤ d+1
  · exact h1.not_ge (F.overlap_one he)
  by_cases he' : r = d+2
  · exact h2.not_ge (F.overlap_two he')
  exact hd.not_ge (F.strict_dimension hc (by omega))

end Joint

variable {r d : ℕ} [NeZero n]

theorem larger_system (p : Pair n r) (hn : 3 ≤ n) (hc : Nat.Coprime 3 n)
    (hd : 1 ≤ d) (hu : d ≤ r) (hl : r < 2*d)
    (ha : Regular p.H d) (hb : Regular p.U (r+1-d)) : prediction n ≤ r := by
  let F : Joint n r d := {
    size := hn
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
  exact F.full_lower hc hl

theorem complementary_lower (p : Pair n r) (hn : 3 ≤ n) (hc : Nat.Coprime 3 n)
    (hd : 1 ≤ d) (hu : d ≤ r)
    (ha : Regular p.H d) (hb : Regular p.U (r+1-d)) : prediction n ≤ r := by
  by_cases h : r < 2*d
  · exact larger_system p hn hc hd hu h ha hb
  have he : r+1-(r+1-d) = d := by omega
  exact larger_system p.flip hn hc (d := r+1-d) (by omega) (by omega) (by omega) hb
    (by rw [he]; exact ha)

theorem full_projection_lower (p : Pair n r) (hn : 3 ≤ n) (hc : Nat.Coprime 3 n)
    (hs : ∀ x : Points p.bigDir p.base, BasisSet p.bigDir (active x.val))
    (hv : Fintype.card (Points p.bigDir p.base) = n)
    (hs' : ∀ x : Points p.flip.dir p.flip.base, BasisSet p.flip.dir (active x.val))
    (hv' : Fintype.card (Points p.flip.dir p.flip.base) = n) : prediction n ≤ r := by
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
  exact complementary_lower p hn hc hd (by omega) ha (by rw [show r+1-d=e by omega];exact hb)

end RankCompetition.NR01.Odd.Cubic
