import LiftHull

namespace SharedLift
open Metric StructureCompetition
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [PseudoMetricSpace E]
variable {ι P : Type*}

/-- Observations and actual, simultaneously admissible finite sets of witnesses. -/
structure Family (ι P E : Type*) where
  ideal : ι → Set E
  label : P → ι
  obs : P → E
  good : Finset P → Prop

variable (D : Family ι P E)

def Extension (A B : Finset P) (T : Finset ι) : Prop :=
  D.good B ∧ A ⊆ B ∧ ∀ p ∈ B, p ∉ A → D.label p ∈ T

/-- A finite initial state may rule out individual lifts, but cannot remove
a whole neighborhood of any admitted observation. -/
def Fresh : Prop :=
  ∀ (A : Finset P), D.good A → ∀ i x, x ∈ D.ideal i → ∀ ε : ℝ, 0 < ε →
    ∃ p ∉ A, D.label p = i ∧ dist x (D.obs p) < ε ∧
      ∃ B : Finset P, D.good B ∧ (B : Set P) = insert p (A : Set P)

variable {D}

theorem nextLift (h : Fresh D) {A : Finset P} (ha : D.good A)
    {T : Finset ι} {i : ι} (hi : i ∈ T) {x : E} (hx : x ∈ D.ideal i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B, Extension D A B T ∧ ∃ p ∈ B, p ∉ A ∧ dist x (D.obs p) < ε := by
  obtain ⟨p,hp,hl,hd,B,hb,eq⟩ := h A ha i x hx ε he
  have ins (q : P) : q ∈ B ↔ q = p ∨ q ∈ A := by
    change q ∈ (B : Set P) ↔ _
    rw [eq]; rfl
  refine ⟨B,⟨hb,fun q hq => (ins q).mpr (.inr hq),?_⟩,p,(ins p).mpr (.inl rfl),hp,hd⟩
  intro q hq hn
  rw [((ins q).mp hq).resolve_right hn,hl]
  exact hi

omit [PseudoMetricSpace E] in
theorem chain {A B C : Finset P} {T : Finset ι} (h : Extension D A B T)
    (k : Extension D B C T) : Extension D A C T := by
  refine ⟨k.1,h.2.1.trans k.2.1,?_⟩
  intro p hp hn
  by_cases hb : p ∈ B
  · exact h.2.2 p hb hn
  · exact k.2.2 p hp hb

def Targets (D : Family ι P E) (T : Finset ι) : Set E :=
  ⋃ i ∈ T, D.ideal i

theorem finiteLift (h : Fresh D) {A : Finset P} (ha : D.good A)
    {T : Finset ι} {Y : Set E} (hy : Y.Finite) (ht : Y ⊆ Targets D T)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B, Extension D A B T ∧
      ∀ y ∈ Y, ∃ p ∈ B, p ∉ A ∧ dist y (D.obs p) < ε := by
  classical
  induction Y,hy using Set.Finite.induction_on with
  | empty => exact ⟨A, ⟨ha,fun _ h => h, fun _ h hn => (hn h).elim⟩, by simp⟩
  | @insert y Y _ _ ih =>
    obtain ⟨B,hb,hu⟩ := ih (Set.Subset.trans (Set.subset_insert y Y) ht)
    obtain ⟨i,hi,hyi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_insert y Y))
    obtain ⟨C,hc,p,hpc,hpn,hd⟩ := nextLift h hb.1 hi hyi he
    refine ⟨C,chain hb hc,?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact ⟨p,hpc,fun z => hpn (hb.2.1 z),hd⟩
    · obtain ⟨q,hq,hn,hr⟩ := hu x hx
      exact ⟨q,hc.2.1 hq,hn,hr⟩

theorem survive (h : Fresh D) {A : Finset P} (ha : D.good A)
    {T : Finset ι} {Y : Set E} (hy : Y.Finite) (ht : Y ⊆ Targets D T)
    {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    ∃ B, Extension D A B T ∧
     ∀ y ∈ Y, ∀ R : Finset P, R.card ≤ k →
          ∃ p ∈ B, p ∉ A ∧ p ∉ R ∧ dist y (D.obs p) < ε := by
  classical
  induction k with
  | zero =>
    obtain ⟨B,hb,hq⟩ := finiteLift h ha hy ht he
    refine ⟨B,hb,?_⟩
    intro y hy R hr
    obtain ⟨p,hp,hn,hd⟩ := hq y hy
    have h0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
    exact ⟨p,hp,hn,by simp [h0],hd⟩
  | succ k ih =>
    obtain ⟨B,hb,hu⟩ := ih
    obtain ⟨C,hc,hv⟩ := finiteLift h hb.1 hy ht he
    refine ⟨C,chain hb hc,?_⟩
    intro y hY R hr
    obtain ⟨p,hp,hn,hd⟩ := hv y hY
    by_cases hpr : p ∈ R
    · have hl : (R.erase p).card ≤ k := by
        rw [Finset.card_erase_of_mem hpr]; omega
      obtain ⟨q,hq,hm,hg,hw⟩ := hu y hY _ hl
      refine ⟨q,hc.2.1 hq,hm,?_,hw⟩
      intro r
      apply hg
      exact Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ hq),r⟩
    · exact ⟨p,hp,fun u => hn (hb.2.1 u),hpr,hd⟩

end
end SharedLift
