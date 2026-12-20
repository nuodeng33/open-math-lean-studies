module
public import SingleGate
public import NoTies
@[expose] public section

/-! The single-live statement holds pointwise, not only outside a null
set. The sign is required only for an actual persistent survivor. -/
open MeasureTheory Real Filter
open scoped NNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {ε η : ℝ} {D : ℕ → Net m}

def EventuallyOne (L : ℕ) (D : ℕ → Net m) :=
  ∀ᶠ n in atTop, ∀ i j, ¬ off L (D n i).2 → ¬ off L (D n j).2 → i = j

def PersistentSign (L : ℕ) (D : ℕ → Net m) :=
  ∀ j, (∀ᶠ n in atTop, ¬off L (D n j).2) →
    (∀ᶠ n in atTop, 0 < (D n j).1) ∨ (∀ᶠ n in atTop, (D n j).1 < 0)

def tail (D : ℕ → Net m) (k n : ℕ) := D (n+k)

theorem Runs.tail_run (d : Runs L ε η D) (k : ℕ) : Runs L ε η (tail D k) := by
  intro n
  unfold tail
  rw [show n+1+k=n+k+1 by omega,d (n+k)]

theorem untail {p : ℕ → Prop} {k : ℕ}
    (h : ∀ᶠ n in atTop, p (n+k)) : ∀ᶠ n in atTop, p n := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨l+k,fun n hn => ?_⟩
  simpa [Nat.sub_add_cancel (show k ≤ n by omega)] using hl (n-k) (by omega)

theorem untail_decides {k : ℕ} (h : Decides L (tail D k)) : Decides L D := by
  rcases h with h|h
  · exact .inl (untail (p:=fun n => 0 < f (D n) (probe L)) (k:=k) h)
  · exact .inr (untail (p:=fun n => f (D n) (probe L) ≤ 0) (k:=k) h)

theorem survivor_decides (v : Regime L ε η) (hg : Generic L ε) (d : Runs L ε η D)
    {j : Fin m} (hr : ∀ i, i ≠ j → off L (D 0 i).2)
    (ha : ∀ n, ¬off L (D n j).2) {s : ℝ} (hs : s^2 = 1)
    (hp : ∀ n, 0 < A s (D n j)) : Decides L D := by
  by_cases hu : escapes s (rows D j)
  · refine partition_decides d v (fun i => ?_)
    by_cases hi : i = j
    · subst i
      exact .inr ⟨s,d.stays v.toValid hs hp,hu⟩
    · exact .inl (still_quiet v (d.fixed (hr i hi)) (hr i hi))
  · exact Sole.decides (s:=s) (j:=j) v hg ⟨d,hr,ha,hs,hp,hu⟩

theorem single_decides (v : Regime L ε η) (hg : Generic L ε) (d : Runs L ε η D)
    (hl : EventuallyOne L D) (hs : PersistentSign L D) : Decides L D := by
  by_cases dead : ∃ n, ∀ j, off L (D n j).2
  · obtain ⟨n,hn⟩ := dead
    refine untail_decides (k:=n) (partition_decides (d.tail_run n) v fun i => .inl ?_)
    have hh : off L (tail D n 0 i).2 := by simpa [tail] using hn i
    exact still_quiet v ((d.tail_run n).fixed hh) hh
  push_neg at dead
  obtain ⟨k,hk⟩ := hl.exists
  obtain ⟨j,hj⟩ := dead k
  have ho (i) (hi : i ≠ j) : off L (D k i).2 := by
    by_contra h
    exact hi (hk i j h hj)
  have hrest (n : ℕ) (hn : k ≤ n) (i) (hi : i ≠ j) : off L (D n i).2 := by
    have hh : off L (tail D k 0 i).2 := by simpa [tail] using ho i hi
    have he := (d.tail_run k).fixed hh (n-k)
    simp only [tail,Nat.sub_add_cancel hn,zero_add] at he
    rw [he]
    exact ho i hi
  have ha (n : ℕ) (hn : k ≤ n) : ¬off L (D n j).2 := by
    obtain ⟨i,hi⟩ := dead n
    have he : i = j := by_contra fun h => hi (hrest n hn i h)
    rwa [←he]
  obtain ⟨s,hs',hp⟩ : ∃ s, s^2 = 1 ∧ ∀ᶠ n in atTop, 0 < A s (D n j) := by
    rcases hs j (eventually_atTop.2 ⟨k,ha⟩) with hp|hp
    · exact ⟨1,by norm_num,by simpa [A] using hp⟩
    · exact ⟨-1,by norm_num,by simpa [A] using hp⟩
  obtain ⟨l,hl⟩ := eventually_atTop.1 hp
  refine untail_decides (k:=l+k) (survivor_decides v hg (d.tail_run (l+k))
    (j:=j) (fun i hi => ?_) (fun n => ?_) hs' (fun n => ?_))
  · exact hrest (0+(l+k)) (by omega) i hi
  · exact ha (n+(l+k)) (by omega)
  · exact hl (n+(l+k)) (by omega)

theorem generic_single_live (hl : Ray.supported L) (hg : ∀ q ∈ Ray.exceptional L, ε ≠ (q:ℝ))
    (he : 0 < ε) (hu : ε ≤ 1) (hp : 0 < η) (hs : η ≤ 1/(512*(B L)^3))
    (ho : EventuallyOne L (evolve L ε η S)) (ha : PersistentSign L (evolve L ε η S)) :
    (∀ᶠ n in atTop, 0 < f (evolve L ε η S n) (probe L)) ∨
    (∀ᶠ n in atTop, f (evolve L ε η S n) (probe L) ≤ 0) := by
  have hL : 4 ≤ L := by unfold Ray.supported at hl;omega
  have hb := bpos L
  have hc : η * (B L)^3 ≤ 1/512 := by
    linarith only [(le_div_iff₀ (by positivity)).mp hs]
  have hsmall : η * B L < 1 := by
    have he' : 1 ≤ B L := by unfold B;linarith [Nat.cast_nonneg (α:=ℝ) L]
    linarith only [hc,mul_le_mul_of_nonneg_left (le_self_pow₀ he' (by decide : 3 ≠ 0)) hp.le]
  exact single_decides (ε:=ε) (η:=η) ⟨⟨by omega,he,hu,hp,hsmall⟩,hL,hc⟩
    ⟨hl,hg⟩ (fun _ => rfl) ho ha

theorem gaussian_single_live (m : ℕ) (v : ℝ≥0)
    (hl : Ray.supported L) (hg : ∀ q ∈ Ray.exceptional L, ε ≠ (q:ℝ))
    (he : 0 < ε) (hu : ε ≤ 1) (hp : 0 < η) (hs : η ≤ 1/(512*(B L)^3)) :
    ∀ᵐ S ∂initial m v, EventuallyOne L (evolve L ε η S) →
      PersistentSign L (evolve L ε η S) → Decides L (evolve L ε η S) :=
  .of_forall fun _ => generic_single_live hl hg he hu hp hs

#print axioms generic_single_live
#print axioms gaussian_single_live

end MAIS.CoinLine.Mixed.Geometry
