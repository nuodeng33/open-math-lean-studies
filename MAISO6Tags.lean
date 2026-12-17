module

public import MAISO6Frequency

@[expose] public section

/-! For extras we reweight the first spike (with distinct ratios >1)
instead of adding a third spike. All right tables are still mixed;
the perturbed squares are separated by support and a two-point ratio. -/
namespace MAIS.O6
noncomputable section
variable {p k : ℕ} {J : Type}

abbrev Slots (p k : ℕ) := (Fin p × Fin p) ⊕ Fin k

def rootA [NeZero p] : Slots p k → Fin p := Sum.elim Prod.fst fun _ => 0
def rootB [NeZero p] : Slots p k → Fin p := Sum.elim Prod.snd fun _ => 0
def ratio : Slots p k → ℝ := Sum.elim (fun _ => 1) fun j => (j.val : ℝ)+2

theorem ratio_pos (j : Slots p k) : 0 < ratio j := by
  rcases j with j|j <;> simp [ratio]; positivity

theorem recover [NeZero p] (i j : Slots p k) (ha : rootA i = rootA j)
    (hb : rootB i = rootB j) (hr : ratio i = ratio j) : i=j := by
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (Prod.ext ha hb)
  · simp [ratio] at hr; linarith [(show 0 ≤ (j.val:ℝ) by positivity)]
  · simp [ratio] at hr; linarith [(show 0 ≤ (i.val:ℝ) by positivity)]
  · simp only [ratio,Sum.elim_inr,add_left_inj,Nat.cast_inj] at hr
    exact congrArg Sum.inr (Fin.ext hr)

def Tagged [NeZero p] (w : Params (Slots p k) p) (s : Slots p k → ℝ) :=
  ∀ j, 0 < s j ∧ (w j).1 = spike (s j * ratio j) (rootA j) ∧
    (w j).2.1 = spike (s j) (rootB j)

variable [NeZero p] {w : Params (Slots p k) p} {s : Slots p k → ℝ}

theorem Tagged.mixed (h : Tagged w s) (hp : 4 ≤ p) (j : Slots p k) :
    ¬ singleFrequency w j := by
  rintro ⟨n,_,_,hr⟩
  rw [(h j).2.2] at hr
  exact spike_mixed hp n (h j).1.ne' _ hr

theorem Tagged.positive (h : Tagged w s) (j : Slots p k) (a b : Fin p)
    (hf : a=rootA j ∨ b=rootB j) : 0 < hidden w j a b := by
  have hp := (h j).1
  have hr := ratio_pos j
  rw [hidden,(h j).2.1,(h j).2.2]
  rcases hf with h|h <;> subst_vars <;>
    simp only [spike,if_true] <;> split_ifs <;> positivity

theorem Tagged.noncancel (h : Tagged w s) (hs : ∀ j, 0 < ∑ c, (w j).2.2 c) :
    noncancelling w := by
  intro L hL
  obtain ⟨⟨a,b⟩,hp⟩ := MAIS.O6Noncancelling.no_cancelling_subset
    (fun j (ab : Fin p × Fin p) => hidden w j ab.1 ab.2) (fun j => (w j).2.2)
    (fun _ _ => sq_nonneg _) (fun j => ⟨(rootA j,rootB j),h.positive j _ _ (Or.inl rfl)⟩)
    hs L hL
  refine ⟨a,b,?_⟩
  by_contra! he
  exact hp.ne' (Finset.sum_eq_zero fun c _ => he c)

omit [NeZero p] in
theorem active_of_noncancel {w : Params J p} (h : noncancelling w) (j : J) : active w j := by
  obtain ⟨a,b,c,hc⟩ := h {j} (Finset.singleton_nonempty _)
  exact ⟨a,b,c,by simpa using hc⟩

theorem Tagged.separate (h : Tagged w s) (hp : 2 ≤ p) : distinctRays w := by
  haveI : Nontrivial (Fin p) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  intro i j r hrel
  have hs (a b : Fin p) (hi : a=rootA i ∨ b=rootB i)
      (ha : rootA j ≠ a) (hb : rootB j ≠ b) : False := by
    have hz : hidden w j a b = 0 := by simp [hidden,(h j).2.1,(h j).2.2,spike,ha,hb]
    have he := h.positive i a b hi
    rw [hrel,hz,mul_zero] at he
    exact he.false
  obtain ⟨a,ha⟩ := exists_ne (rootA j)
  obtain ⟨b,hb⟩ := exists_ne (rootB j)
  have h₁ : rootA i = rootA j := by
    by_contra he
    exact hs _ b (Or.inl rfl) (Ne.symm he) hb.symm
  have h₂ : rootB i = rootB j := by
    by_contra he
    exact hs a _ (Or.inr rfl) ha.symm (Ne.symm he)
  have h3 := hrel a (rootB j)
  have h4 := hrel (rootA j) b
  simp only [hidden,(h i).2.1,(h i).2.2,(h j).2.1,(h j).2.2,spike,h₁,h₂,
    if_neg ha.symm,if_neg hb.symm,if_true,zero_add,add_zero,mul_pow] at h3 h4
  rw [← mul_assoc,← h3] at h4
  apply recover i j h₁ h₂
  have he := mul_left_cancel₀ (pow_ne_zero 2 (h i).1.ne') h4
  nlinarith [ratio_pos i,ratio_pos j]

#print axioms Tagged.separate
#print axioms Tagged.mixed
#print axioms Tagged.noncancel
end
end MAIS.O6
