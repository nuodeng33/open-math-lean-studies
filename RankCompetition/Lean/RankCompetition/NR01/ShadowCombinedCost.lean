module

public import RankCompetition.NR01.ShadowAgreeTrace

/-!
# Two-sided bounds in terms of singular selected vertices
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

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

variable {V T : Submodule ℝ (Fin r → ℝ)} [NeZero n] {p : Pair n r} {i : Fin n}

variable {F : Perimeter n r d} {k l : ℕ}

omit [NeZero n] in
theorem Supply.uniform (s : Supply F 0) : Available F.H d s.X := by
  have he : s.Z = ∅ := Finset.card_eq_zero.mp s.count
  exact ⟨fun i => s.regular i (by simp [he]),fun i hi => (s.ready i hi (by simp [he])).2⟩

theorem Supply.both (s : Supply F 0) (t : Supply F.dual 0)
    (hn : 35 ≤ n) (hd : d ≤ 7) (hk : r+1-d ≤ 7)
    (h : F.PairWide) (h' : F.dual.PairWide) : n ≤ 2*(d*4 + (r+1-d)*4) := by
  let G : Restricted n r d := {
    size := F.size
    dim := F.dim
    pos := F.pos
    H := F.H
    U := F.U
    nonneg := F.nonneg
    row_nonneg := F.row_nonneg
    prod := F.prod
    X := s.X
    Y := t.X
    cols := s.uniform
    rows := t.uniform
  }
  exact (G.four_bound hn (by omega) (by omega) h h').trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add s.weak t.weak))

def cost (d d' k l : ℕ) :=
  d*(4+k) + d*(4-3*k) + 5*(d'*(4-3*l)) + 19*k + 17*l

theorem Supply.bound (s : Supply F k) (t : Supply F.dual l)
    (hn : 35 ≤ n) (hd : d ≤ 7) (hk : r+1-d ≤ 7)
    (h : F.PairWide) (hcap : ∀ U : Finset (Fin r), U.card = d+1 → (F.block U).card ≤ 5) :
    n ≤ cost d (r+1-d) k l := by
  have hle := F.patch_count hn hd hk h hcap s.isolated s.ready t.ready s.regular t.regular
  rw [s.count,t.count] at hle
  apply hle.trans
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add s.strong s.weak)
    (Nat.mul_le_mul_left _ t.weak)) le_rfl) le_rfl

theorem combined_cost (h : Agree p V T) (h' : Agree p.flip T V)
    (hs : Side p V) (ht : Side p.flip T)
    (hn : 35 ≤ n) (hr : 3 ≤ r) (hd : 1 ≤ d) (hu : d ≤ r) (hb : d ≤ 7) (hk : r+1-d ≤ 7)
    (hp : Capacity (normal p V) p.base d n)
    (hp' : Capacity (normal p.flip T) p.flip.base (r+1-d) n)
    {e : Fin n ↪ Points (normal p V) p.base} (he : Selected p V e)
    {f : Fin n ↪ Points (normal p.flip T) p.flip.base} (hf : Selected p.flip T f) :
    (irregular e).card ≤ 1 ∧ (irregular f).card ≤ 1 ∧
    ((irregular e).card = 0 → (irregular f).card = 0 → n ≤ 2*(d*4+(r+1-d)*4)) ∧
    n ≤ cost d (r+1-d) (irregular e).card (irregular f).card := by
  obtain ⟨G,hG,hG',hw,hw'⟩ := joint_selection h h' hs ht (by omega) hd hu hp.pairs hp'.pairs he hf
  obtain ⟨s⟩ := hp.supply hr (hs.no_ray (by omega)) G e hG
  obtain ⟨g,hg,hc⟩ := turn_rev f
  obtain ⟨t⟩ := hp'.supply hr (ht.no_ray (by omega)) G.dual g
    (fun i => by rw [hg];exact hG' i)
  rw [hc] at t
  refine ⟨s.few,t.few,?_,?_⟩
  · intro h₁ h₂
    rw [h₁] at s
    rw [h₂] at t
    exact s.both t hn hb hk hw hw'
  obtain ⟨M⟩ := he.picture hs (by omega)
  exact s.bound t hn hb hk hw (fun _ hu => patch_cap G M hp.escape
    (fun i => by rw [hG]; exact (e i).property) hu)

end RankCompetition.NR01.Odd.Cubic
