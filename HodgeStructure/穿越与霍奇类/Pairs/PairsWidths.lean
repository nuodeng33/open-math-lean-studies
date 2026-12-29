import PairsScore

noncomputable section
namespace RootBudget

open StructureCompetition SupportChoice Finset
variable {ι B : Type} [Fintype ι] [DecidableEq ι]
variable {S : B → Word ι → Prop} {r j : ℕ}

variable [Nonempty B]

def width (j r : ℕ) : ℝ := if j ≤ r then Real.sqrt (((j:ℝ)-1)/j) else 1

theorem uniformCounting {q : ℕ} (hj : 1 ≤ j) (hr : 1 ≤ r)
    (hcard : Fintype.card (Word ι) = j * q)
    (hlo : ∀ b, (accepted S b).card ≤ q) :
    Real.sqrt (((j:ℝ)-1)/j) ≤ faceScore (accepted S) r := by
  classical
  apply uniform_lower _ hr
  intro b
  have hc :
      q + (univ.filter (fun i => i ∉ accepted S b)).card ≥ Fintype.card (Word ι) := by
    have hcount := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Word ι))) (fun i => i ∈ accepted S b)
    simp only [filter_mem_eq_inter,univ_inter,card_univ] at hcount
    exact hcount ▸ Nat.add_le_add_right (hlo b) _
  have hc' : (q:ℝ) + (univ.filter (fun i => i ∉ accepted S b)).card ≥
      Fintype.card (Word ι) := by exact_mod_cast hc
  rw [hcard,Nat.cast_mul] at hc' ⊢
  have h0 : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from hj)
  rw [←mul_assoc,div_mul_cancel₀ _ h0.ne']
  linarith

theorem widthFormula {q : ℕ} (hj : 1 ≤ j) (hr : 1 ≤ r)
    (hcard : Fintype.card (Word ι) = j*q)
    (hmin : ∀ z, FitsWith S z ↔ j ≤ z) (hlo : ∀ b, (accepted S b).card ≤ q) :
    faceScore (accepted S) r = width j r := by
  unfold width
  split
  · rename_i ht
    exact le_antisymm (completeUpper hj ht ((hmin _).mpr le_rfl))
      (uniformCounting hj hr hcard hlo)
  · rename_i ht
    exact emptyLower hr (mt (hmin _).mp ht)

variable {K : Type} [Field K] [NeZero (2:K)] {n m k : ℕ} {s : Polynomial K}

theorem evenWidth (hs : IsRootJet (2*m) s) (hm : 0 < m)
    (hu : upperData (2*m) s m k S) (hr : 1 ≤ r) :
    faceScore (accepted S) r = 0 := by
  have he := widthFormula (S:=S) (q:=Fintype.card (Word ι)) (j:=1) le_rfl hr
    (one_mul _).symm (fun _ => even_iff hs hm hu) (fun _ => card_le_univ _)
  simpa [width,hr] using he

theorem oddWidth (hs : IsRootJet (2*m+1) s) (hm : 0 < m)
    (hl : lowerData (2*m+1) s m k S) (hu : upperData (2*m+1) s m k S)
    (hk : k ≤ Fintype.card ι) (hr : 1 ≤ r) :
    faceScore (accepted S) r = width (2^(Fintype.card ι-k)) r := by
  apply widthFormula (q:=2^k) (Nat.one_le_pow _ _ (by decide)) hr _ (fun _ => odd_iff hs hm hl hu hk)
    (perStrategy hs hm hl)
  rw [wordsCount,←pow_add,Nat.sub_add_cancel hk]


end RootBudget
