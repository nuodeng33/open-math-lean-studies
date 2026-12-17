module

public import MAISO2WeightStep

@[expose] public section

/-! Search as a continuation on actual Plans. A bad shifted grid is
free to return any label; no regularity is required of its responses. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}


omit [Fintype G] [MeasurableSingletonClass G] in
theorem Plan.half {u v : Payoff Q K} (hu : Plan Q K ζ n u) (hv : Plan Q K ζ n v) :
    Plan Q K ζ n (fun π i x => (u π i x+v π i x)/2) := by
  let P : Fin 2 → Payoff Q K := ![u,v]
  have h (j : Fin 2) : Plan Q K ζ n (P j) := by
    fin_cases j
    · exact hu
    · exact hv
  have hs : (fun _ : Fin 2 => (1:ℝ)/2) ∈ stdSimplex ℝ (Fin 2) :=
    ⟨fun _ => by norm_num,by norm_num [Fin.sum_univ_two]⟩
  obtain ⟨μ,hμ,hi⟩ := finite_law hs
  letI := hμ
  convert Plan.tape μ P h (fun π j x => (hi (fun t => P t π j x)).1) using 1
  funext π j x
  rw [(hi (fun t => P t π j x)).2,Fin.sum_univ_two]
  change (u π j x+v π j x)/2 = 1/2*u π j x+1/2*v π j x
  ring

def decay (b : ℝ) := 1-b^2/24

variable [LinearOrder I]
def solid (L U : I → Q) (π : Policy Q) (ζ b : ℝ) (j : I) :=
  ∀ m, reliable (fun k => m ≤ k) j (freqAt ζ π (L m)) b ∧
       reliable (fun k => m < k) j (freqAt ζ π (U m)) b

def handles (P : I → Premise Q K) (L U : I → Q) (ζ b B : ℝ)
    (v : I → ℝ) (g : Payoff Q K) :=
  (∀ π i x, (∀ j, P j π i x) → g π i x ≤ B) ∧
  (∀ π i x j, P j π i x → solid L U π ζ b j → g π i x ≤ B+v j)

variable {P : I → Premise Q K} {L U : I → Q} {b B : ℝ} {M : ℕ}

omit [Fintype G] [MeasurableSingletonClass G] in
theorem advance (hz : ζ ∈ Ico (0:ℝ) (1/2)) (hb : 0 < b)
    (w : I → ℝ) (hw : ∀ j, 0 < w j)
    (d : ℝ) (hd : 0 ≤ d) (q : Q) (s : I → Prop)
    (hs : ∀ π j, solid L U π ζ b j → reliable s j (freqAt ζ π q) b)
    (ih : ∀ w : I → ℝ, (∀ j, 0 < w j) → ∃ g, Plan Q K ζ n g ∧
      handles P L U ζ b B (fun j => d * ratio w j) g) :
    ∃ g, Plan Q K ζ (n+1) g ∧
      handles P L U ζ b B (fun j => d * (ratio w j - b^2/6*(crossMass w s j / w j))) g := by
  obtain ⟨u,hu,hu1,hu2⟩ := ih _ (boost_pos hb hw (fun j => ¬s j))
  obtain ⟨v,hv,hv1,hv2⟩ := ih _ (boost_pos hb hw s)
  refine ⟨_, Plan.ask q hu hv, ?_,?_⟩
  · intro π i x hp
    obtain ⟨hl,hr⟩ := freq_unit hz π q
    linarith only [mul_le_mul_of_nonneg_left (hu1 π i x hp) (sub_nonneg.mpr hr),
      mul_le_mul_of_nonneg_left (hv1 π i x hp) hl]
  · intro π i x j hp h
    obtain ⟨hl,hr⟩ := freq_unit hz π q
    linarith only [mul_le_mul_of_nonneg_left (hu2 π i x j hp h) (sub_nonneg.mpr hr),
      mul_le_mul_of_nonneg_left (hv2 π i x j hp h) hl,
      mul_le_mul_of_nonneg_left (boost_bound s j hw hb (hs π j h)) hd]

#print axioms Plan.half
#print axioms advance

omit [Fintype G] in
theorem weighted_search [Nonempty I] (hz : ζ ∈ Ico (0:ℝ) (1/2)) (hb : 0 < b) (bu : b ≤ 1)
    (hB : 0 ≤ B) (hs : ∀ j, guarantees (P j) ζ M B)
    (L U : I → Q) (n : ℕ) (w : I → ℝ) (hw : ∀ j, 0 < w j) :
    ∃ g, Plan Q K ζ (M+n) g ∧
      handles P L U ζ b B (fun j => (decay b)^n * ratio w j) g := by
  have hd : 0 ≤ decay b := by unfold decay; nlinarith
  induction n generalizing w with
  | zero =>
    obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
    obtain ⟨g,hg,hg'⟩ := hs m
    refine ⟨g,hg,fun π i x hx => hg' π i x (hx m),?_⟩
    intro π i x j hj _
    have hp (k : I) : 0 ≤ if k = j then (0:ℝ) else w k := by split; exact le_rfl; exact (hw k).le
    simp only [pow_zero,one_mul]
    unfold ratio
    by_cases he : m=j
    · subst m
      exact (hg' π i x hj).trans (le_add_of_nonneg_right
        (div_nonneg (Finset.sum_nonneg (fun k _ => hp k)) (hw j).le))
    · have hv : w m ≤ rival w j := by
        simpa [he,rival] using Finset.single_le_sum (f:=fun k => if k=j then (0:ℝ) else w k)
          (fun k _ => hp k) (Finset.mem_univ m)
      exact (hg.bounds hz π i x).2.trans
        (le_add_of_nonneg_of_le hB ((one_le_div (hw j)).mpr ((hm j (Finset.mem_univ _)).trans hv)))
  | succ n ih =>
    obtain ⟨m,hm⟩ := median_split w (fun j => (hw j).le)
    obtain ⟨g,hg,hg1,hg2⟩ := advance hz hb w hw _ (pow_nonneg hd n) (L m)
      (fun j => m ≤ j) (fun π j h => (h m).1) ih
    obtain ⟨f,hf,hf1,hf2⟩ := advance hz hb w hw _ (pow_nonneg hd n) (U m)
      (fun j => m < j) (fun π j h => (h m).2) ih
    refine ⟨_,Plan.half hg hf,?_,?_⟩
    · intro π i x h
      linarith only [hg1 π i x h,hf1 π i x h]
    · intro π i x j h hh
      have hm' := div_le_div_of_nonneg_right (hm j) (hw j).le
      rw [mul_div_assoc,add_div] at hm'
      change ratio w j ≤ _ at hm'
      have hs' := mul_le_mul_of_nonneg_left hm' (mul_nonneg (pow_nonneg hd n) (sq_nonneg b))
      rw [pow_succ (decay b)]
      simp only [decay] at hs' ⊢
      have hv := hg2 π i x j h hh
      have hu := hf2 π i x j h hh
      simp only [decay] at hv hu
      linarith only [hv,hu,hs']

#print axioms weighted_search

omit [Fintype G] in
theorem ordered_search [Nonempty I] (hz : ζ ∈ Ico (0:ℝ) (1/2)) (hb : 0 < b) (bu : b ≤ 1)
    (hB : 0 ≤ B) (hs : ∀ j, guarantees (P j) ζ M B)
    (L U : I → Q) (n : ℕ) (H : Premise Q K)
    (hH : ∀ π i x, H π i x → (∀ j, P j π i x) ∨ ∃ j, P j π i x ∧ solid L U π ζ b j) :
    guarantees H ζ (M+n) (B+(decay b)^n * Fintype.card I) := by
  have hd : 0 ≤ decay b := by unfold decay; nlinarith
  obtain ⟨g,hg,hg1,hg2⟩ := weighted_search hz hb bu hB hs L U n (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨g,hg,?_⟩
  intro π i x h
  rcases hH π i x h with hu|⟨j,hj,hq⟩
  · exact (hg1 π i x hu).trans (le_add_of_nonneg_right (by positivity))
  have hle : ratio (fun _ : I => 1) j ≤ (Fintype.card I:ℝ) := by
    unfold ratio rival
    rw [div_one]
    simpa using (Finset.sum_le_sum (s:=Finset.univ)
      (f:=fun k => if k=j then (0:ℝ) else 1) (g:=fun _ => 1) (by intro k _;by_cases he : k=j <;> simp [he]))
  exact (hg2 π i x j hj hq).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hle (pow_nonneg hd n)) B)

#print axioms ordered_search

end
end MAIS.O2.Radius
