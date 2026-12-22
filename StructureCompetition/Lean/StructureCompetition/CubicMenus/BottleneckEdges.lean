module

public import StructureCompetition.CubicMenus.Optimization

/-!
# Individual endpoint and gap costs

Isolate one test by filling in all other indices. Adjacent indices at
distance one cannot carry a positive gap test. This recovers a maximum
for each test directly from the attained worst error of one menu.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

variable {n : ℕ} {t b w : ℝ} {p q : Fin (n+1)}

/-- An initial segment leaves only its right endpoint test. -/
def isolatedEndMenu (p : Fin (n+1)) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun i => i ≤ p)

/-- Removing the open interval (p,q) leaves only the test of this gap. -/
def isolatedGapMenu (p q : Fin (n+1)) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun i => i ≤ p ∨ q ≤ i)

lemma isolatedEndMenu_nonempty (p : Fin (n+1)) : (isolatedEndMenu p).Nonempty :=
  ⟨p, by simp [isolatedEndMenu]⟩

lemma isolatedGapMenu_nonempty (p q : Fin (n+1)) : (isolatedGapMenu p q).Nonempty :=
  ⟨p, by simp [isolatedGapMenu]⟩

lemma isolatedEndMenu_test_iff : MenuTest b t w (isolatedEndMenu p) ↔ EndTest n b t w p.val := by
  constructor
  · rintro (⟨r,hr,h⟩|⟨r,hr,u,hu,hru,_⟩|⟨i,j,ha,u,v,hu,hv,hs,_⟩)
    · have h1 : p ≤ r := hr.2 (by simp [isolatedEndMenu])
      have h2 : r ≤ p := (Finset.mem_filter.mp hr.1).2
      rwa [le_antisymm h2 h1] at h
    · have h : r ≤ 0 := hr.2 (by simp [isolatedEndMenu])
      simp only [Fin.le_def,Fin.val_zero] at h
      omega
    · have hj := (Finset.mem_filter.mp ha.2.1).2
      let z : Fin (n+1) := ⟨i.val+1,by omega⟩
      have hz : z ∈ isolatedEndMenu p := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        simp only [Fin.le_def,z]
        omega
      have hh := ha.2.2.2 z hz
      simp only [Fin.le_def,z] at hh
      omega
  · intro h
    exact .inl ⟨p,⟨by simp [isolatedEndMenu],fun _ hi => (Finset.mem_filter.mp hi).2⟩,h⟩

lemma isolatedGapMenu_adjacent (h : p < q) : Adjacent (isolatedGapMenu p q) p q :=
  ⟨by simp [isolatedGapMenu],by simp [isolatedGapMenu],h,fun _ hi => (Finset.mem_filter.mp hi).2⟩

lemma isolatedGapMenu_test_iff (h : p < q) :
    MenuTest b t w (isolatedGapMenu p q) ↔ GapTest n b t w p.val q.val := by
  constructor
  · rintro (⟨r,hr,u,hu,hru,_⟩|⟨r,hr,u,hu,hru,_⟩|⟨i,j,ha,u,v,hu,hv,hs,hc⟩)
    · have h1 : Fin.last n ≤ r :=
        hr.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr (Fin.le_last q)⟩)
      simp only [Fin.le_def,Fin.val_last] at h1
      omega
    · have h1 : r ≤ 0 := hr.2 (by simp [isolatedGapMenu])
      simp only [Fin.le_def,Fin.val_zero] at h1
      omega
    · have hi := (Finset.mem_filter.mp ha.1).2
      have hj := (Finset.mem_filter.mp ha.2.1).2
      have hp := ha.2.2.2 p (by simp [isolatedGapMenu])
      have hq := ha.2.2.2 q (by simp [isolatedGapMenu])
      let z : Fin (n+1) := ⟨i.val+1,by omega⟩
      have hz : ¬ (z ≤ p ∨ q ≤ z) := by
        intro hz
        have hh := ha.2.2.2 z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
        simp only [Fin.le_def,z] at hh
        omega
      simp only [Fin.le_def,z] at hz
      obtain rfl : i = p := by omega
      obtain rfl : j = q := by omega
      exact ⟨u,v,hu,hv,hs,hc⟩
  · intro hg
    exact .inr (.inr ⟨p,q,isolatedGapMenu_adjacent h,hg⟩)

lemma menuValue_greatest_success (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n)
    {T : Finset (Fin (n+1))} (hne : T.Nonempty) :
    IsGreatest (successfulErrors b t T) (menuValue b t T) := by
  have he := menuValue_isGreatest (𝕜 := ℝ) ht hb hn hne
    (isCompact_sphere _ _) Set.Subset.rfl Metric.sphere_subset_closedBall
  rw [menuValue,he.csSup_eq]
  exact he

/-- The cost for a sign with p retained slots. The opposite sign uses the reflected count. -/
noncomputable def endValue (b t : ℝ) (p : Fin (n+1)) := menuValue b t (isolatedEndMenu p)

/-- The largest successful error of an individual gap, with zero included. -/
noncomputable def gapValue (b t : ℝ) (p q : Fin (n+1)) := menuValue b t (isolatedGapMenu p q)

/-- Endpoint cost, with zero as the default if no positive test succeeds. -/
theorem endValue_isGreatest (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n) (p : Fin (n+1)) :
    IsGreatest {w : ℝ | w = 0 ∨ 0 < w ∧ EndTest n b t w p.val} (endValue b t p) := by
  simpa only [successfulErrors, isolatedEndMenu_test_iff, endValue] using
    menuValue_greatest_success ht hb hn (isolatedEndMenu_nonempty p)

/-- Gap cost, including adjacent integers whose only possible cost is zero. -/
theorem gapValue_isGreatest (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n) (h : p < q) :
    IsGreatest {w : ℝ | w = 0 ∨ 0 < w ∧ GapTest n b t w p.val q.val} (gapValue b t p q) := by
  simpa only [successfulErrors, isolatedGapMenu_test_iff h, gapValue] using
    menuValue_greatest_success ht hb hn (isolatedGapMenu_nonempty p q)

/-- The default endpoint cost is exactly zero when no positive test succeeds. -/
theorem endValue_eq_zero_iff (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n) (p : Fin (n+1)) :
    endValue b t p = 0 ↔ ∀ w > 0, ¬EndTest n b t w p.val := by
  have hm := endValue_isGreatest ht hb hn p
  constructor
  · intro h w hw htest
    exact hw.not_ge ((hm.2 (.inr ⟨hw,htest⟩)).trans_eq h)
  · intro h
    exact hm.1.resolve_right fun hw => h _ hw.1 hw.2

/-- The same convention applies separately to each gap. -/
theorem gapValue_eq_zero_iff (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n) (h : p < q) :
    gapValue b t p q = 0 ↔ ∀ w > 0, ¬GapTest n b t w p.val q.val := by
  have hm := gapValue_isGreatest ht hb hn h
  constructor
  · intro hz w hw htest
    exact hw.not_ge ((hm.2 (.inr ⟨hw,htest⟩)).trans_eq hz)
  · intro hz
    exact hm.1.resolve_right fun hw => hz _ hw.1 hw.2

theorem endValue_full (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n) :
    endValue b t (Fin.last n) = 0 := by
  rw [endValue_eq_zero_iff ht hb hn]
  rintro w hw ⟨u,hu,h,_⟩
  rw [Fin.val_last] at h
  omega

theorem gapValue_one_step (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n)
    (h : p.val+1 = q.val) : gapValue b t p q = 0 := by
  rw [gapValue_eq_zero_iff ht hb hn (show p < q by omega)]
  rintro w hw ⟨u,v,hu,hv,hs,_⟩
  omega

variable {T : Finset (Fin (n+1))}

/-- Reflect a cut across the midpoint of the ordered count set. -/
def reflectCut (p : Fin (n+1)) : Fin (n+1) := ⟨n-p.val,by omega⟩

/-- Both endpoints and exactly the adjacent pairs of the selected counts. -/
def endpointAndGapCosts (b t : ℝ) (T : Finset (Fin (n+1))) : Set ℝ :=
  {c | (∃ p, IsGreatest (T : Set (Fin (n+1))) p ∧ c = endValue b t p) ∨
       (∃ q, IsLeast (T : Set (Fin (n+1))) q ∧ c = endValue b t (reflectCut q)) ∨
       (∃ p q, Adjacent T p q ∧ c = gapValue b t p q)}

/-- Every nonempty menu has an attained maximum among its endpoint and gap costs. -/
theorem menuValue_bottleneck (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n) (hne : T.Nonempty) :
    IsGreatest (endpointAndGapCosts b t T) (menuValue b t T) := by
  have hm := menuValue_greatest_success ht hb hn hne
  have upper : ∀ c ∈ endpointAndGapCosts b t T, c ≤ menuValue b t T := by
    rintro _ (⟨p,hp,rfl⟩|⟨q,hq,rfl⟩|⟨i,j,hadj,rfl⟩)
    · apply hm.2
      rcases (endValue_isGreatest ht hb hn p).1 with h|⟨h,hc⟩
      · exact .inl h
      · exact .inr ⟨h,.inl ⟨p,hp,hc⟩⟩
    · apply hm.2
      rcases (endValue_isGreatest ht hb hn (reflectCut q)).1 with h|⟨h,hc⟩
      · exact .inl h
      · exact .inr ⟨h,.inr (.inl ⟨q,hq,hc⟩)⟩
    · apply hm.2
      rcases (gapValue_isGreatest ht hb hn hadj.2.2.1).1 with h|⟨h,hc⟩
      · exact .inl h
      · exact .inr ⟨h,.inr (.inr ⟨i,j,hadj,hc⟩)⟩
  refine ⟨?_,fun _ h => upper _ h⟩
  have hit {c : ℝ} (hc : c ∈ endpointAndGapCosts b t T) (h : menuValue b t T ≤ c) :
      menuValue b t T ∈ endpointAndGapCosts b t T := by rw [le_antisymm h (upper c hc)]; exact hc
  rcases hm.1 with h0 | ⟨hw,⟨p,hp,h⟩|⟨q,hq,h⟩|⟨i,j,hadj,h⟩⟩
  · let k := T.max' hne
    have hk : IsGreatest (T : Set (Fin (n+1))) k := ⟨T.max'_mem hne, fun _ hx => T.le_max' _ hx⟩
    exact hit (.inl ⟨k,hk,rfl⟩) ((endValue_isGreatest ht hb hn k).2 (.inl h0))
  · exact hit (.inl ⟨p,hp,rfl⟩) ((endValue_isGreatest ht hb hn p).2 (.inr ⟨hw,h⟩))
  · exact hit (.inr (.inl ⟨q,hq,rfl⟩)) ((endValue_isGreatest ht hb hn (reflectCut q)).2 (.inr ⟨hw,h⟩))
  · exact hit (.inr (.inr ⟨i,j,hadj,rfl⟩)) ((gapValue_isGreatest ht hb hn hadj.2.2.1).2 (.inr ⟨hw,h⟩))

end StructureCompetition.CubicMenus
