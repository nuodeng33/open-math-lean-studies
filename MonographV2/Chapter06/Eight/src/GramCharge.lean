import MainBudget
namespace MF25.ChapterSix.GramCharge
open StructureCompetition.PencilSelection
noncomputable section
variable {d : ℕ} {D Z : Finset ℕ}
variable {v : ℕ → Fin d → ℝ}
abbrev Form (d : ℕ) := (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ

/-- A basis of the actual gate-factor columns, extending the prescribed independent rows. -/
theorem choose_rows (hs : LinearIndepOn ℝ v (Z:Set ℕ)) (hZD : Z⊆D) :
    ∃ B : Finset ℕ, B⊆D ∧ Z⊆B ∧ B.card ≤ d ∧
    ∀ i∈D, ∃ c : B→ℝ, (∑ b, c b • v b.val) = v i := by
  obtain ⟨T,hTD,hZT,hsp,hi⟩ := exists_linearIndepOn_extension hs (show (Z:Set ℕ)⊆D from hZD)
  let hf := D.finite_toSet.subset hTD
  let B := hf.toFinset
  have he : (B:Set ℕ)=T := hf.coe_toFinset
  have hI : LinearIndependent ℝ (fun b : B => v b.val) := by
    change LinearIndepOn ℝ v (B:Set ℕ); rwa [he]
  refine ⟨B,?_,?_,?_,?_⟩
  · intro i hi; apply hTD;exact he ▸ (show i∈(B:Set ℕ) from hi)
  · intro i hi; change i∈(B:Set ℕ);rw [he];exact hZT hi
  · simpa using hI.fintype_card_le_finrank
  intro i hi
  apply (Submodule.mem_span_image_finset_iff_exists_fun ℝ).mp
  rw [he]
  exact hsp (Set.mem_image_of_mem _ hi)

def cost (n q u : ℕ) := (n-q)*q + q.choose 2 + (q-u)

/-- The symmetric Gram data over the coefficient field, with zero entries on chosen
independent diagonal rows omitted. This bound concerns the Gram values, not coordinates
of a chosen Euclidean basis, so it requires no changes of the original gate program. -/
theorem pay_basis (F : Form d) (sym : ∀ i j, F (v i) (v j)=F (v j) (v i))
    (ind : LinearIndepOn ℝ v (Z:Set ℕ)) (hZD : Z⊆D)
    (zeroDiag : ∀ i∈Z, F (v i) (v i)=0) :
    ∃ (q : ℕ) (t : Finset ℝ), q≤min d D.card ∧ t.card≤cost D.card q Z.card ∧
      ∀ i∈D, ∀ j∈D, F (v i) (v j)∈scalars t := by
  classical
  obtain ⟨B,hBD,hZB,hrdim,hcoord⟩ := choose_rows ind hZD
  choose cs hcs using hcoord
  let f (i j : ℕ) : ℝ := if hi : i∈D then if hj : j∈B then cs i hi ⟨j,hj⟩ else 0 else 0
  let C := ((D\B) ×ˢ B).image (fun p => f p.1 p.2)
  let P := ((B×ˢB).filter (fun p => p.1<p.2)).image (fun p => F (v p.1) (v p.2))
  let L := (B\Z).image (fun i => F (v i) (v i))
  let t := C ∪ P ∪ L
  have hC : C.card≤(D.card-B.card)*B.card := by
    exact Finset.card_image_le.trans (by rw [Finset.card_product,Finset.card_sdiff_of_subset hBD])
  have hP : P.card≤B.card.choose 2 := Finset.card_image_le.trans Finset.card_product_filter_lt.le
  have hL : L.card≤B.card-Z.card := Finset.card_image_le.trans (Finset.card_sdiff_of_subset hZB).le
  refine ⟨B.card,t,le_min hrdim (Finset.card_le_card hBD),?_,?_⟩
  · exact (Finset.card_union_le ..).trans ((Nat.add_le_add_right (Finset.card_union_le ..) _).trans
      (Nat.add_le_add (Nat.add_le_add hC hP) hL))
  have coord (i) (hi : i∈D) (hnb : i∉B) (b : B) : cs i hi b∈scalars t := by
    apply scalar_recorded
    apply Finset.mem_union_left; apply Finset.mem_union_left
    have he : cs i hi b=f i b := by simp [f,hi,b.property]
    rw [he];exact Finset.mem_image.mpr ⟨(i,b.val),Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hi,hnb⟩,b.property⟩,rfl⟩
  have strict (i j) (hi : i∈B) (hj : j∈B) (hlt : i<j) : F (v i) (v j)∈scalars t := by
    apply scalar_recorded; apply Finset.mem_union_left;apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hlt⟩,rfl⟩
  have base (i j) (hi : i∈B) (hj : j∈B) : F (v i) (v j)∈scalars t := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact strict _ _ hi hj lt
    · by_cases hz : i∈Z
      · rw [zeroDiag _ hz];exact zero_mem _
      apply scalar_recorded;apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,hz⟩,rfl⟩
    rw [sym];exact strict _ _ hj hi gt
  have ext1 (i j) (hi : i∈D) (hj : j∈B) : F (v i) (v j)∈scalars t := by
    by_cases hb : i∈B
    · exact base _ _ hb hj
    rw [← hcs i hi, map_sum, LinearMap.sum_apply]
    apply sum_mem; intro b _
    simpa only [map_smul, LinearMap.smul_apply,smul_eq_mul] using
      mul_mem (coord i hi hb b) (base _ _ b.property hj)
  intro i hi j hj
  by_cases hb : j∈B
  · exact ext1 _ _ hi hb
  rw [← hcs j hj, map_sum]
  apply sum_mem; intro b _
  simpa only [map_smul,smul_eq_mul] using mul_mem (coord j hj hb b) (ext1 _ _ hi b.property)

/-- The six-gate prefix has precisely seven positive pivot rows. Two independent
bilinear products therefore cost at most 22 coefficients in total, or 21 when
the top square vanishes. The zero-column branch is included. -/
theorem seven_four {D : Finset ℕ} {v : ℕ → Fin 4 → ℝ}
    (F : Form 4) (sym : ∀ i j, F (v i) (v j)=F (v j) (v i))
    (hn : D.card=7) (cut : Bool) (hcut : cut=true → ∃ h∈D, F (v h) (v h)=0) :
    ∃ t : Finset ℝ, t.card ≤ (if cut then 21 else 22) ∧
      ∀ i∈D, ∀ j∈D, F (v i) (v j)∈scalars t := by
  classical
  cases cut with
  | false =>
    obtain ⟨q,t,hq,hc,hh⟩ := pay_basis (D:=D) (Z:=∅) F sym (by simp)
      (Finset.empty_subset _) (by simp)
    refine ⟨t,hc.trans ?_,hh⟩
    rw [hn] at hq ⊢; simp only [Finset.card_empty]; have hq' : q≤4 := hq.trans (min_le_left ..)
    interval_cases q <;> decide
  | true =>
    obtain ⟨h,hh,hzero⟩ := hcut rfl
    by_cases hv : v h=0
    · obtain ⟨q,t,hq,hc,hpay⟩ := pay_basis (D:=D.erase h) (Z:=∅) F sym (by simp)
        (Finset.empty_subset _) (by simp)
      refine ⟨t,hc.trans ?_,?_⟩
      · rw [Finset.card_erase_of_mem hh,hn]; simp only [Finset.card_empty]
        have hq' : q≤4 := hq.trans (min_le_left ..)
        interval_cases q <;> decide
      intro i hi j hj
      by_cases hi' : i=h
      · rw [hi',hv];simp
      by_cases hj' : j=h
      · rw [hj',hv];simp
      exact hpay i (Finset.mem_erase.mpr ⟨hi',hi⟩) j (Finset.mem_erase.mpr ⟨hj',hj⟩)
    have hind : LinearIndepOn ℝ v (({h}:Finset ℕ):Set ℕ) := by simpa using hv
    obtain ⟨q,t,hq,hc,hpay⟩ := pay_basis (D:=D) (Z:={h}) F sym hind
      (Finset.singleton_subset_iff.mpr hh) (by simpa using hzero)
    refine ⟨t,hc.trans ?_,hpay⟩
    rw [hn];simp only [Finset.card_singleton]
    have hq' : q≤4 := hq.trans (min_le_left ..)
    interval_cases q <;> decide

#print axioms pay_basis
#print axioms seven_four
end
end MF25.ChapterSix.GramCharge
