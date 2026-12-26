module

public import RA18.SparseBoundaryCut

/-! Remove vanishing labels after restricting the column space.
The witness output is restricted along with the rows. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r : ℕ}
  {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}

/-- Feasible threshold in a positive-weight obstruction of the given rank. -/
def Threshold (r : ℕ) (t : ℝ) : Prop :=
  ∃ (n : ℕ) (B : Frame n r) (v : Fin n → ℝ),
    Function.Injective B.mulVec ∧ (∀ j, 0 < v j) ∧ Obstructed B v ∧ ∑ j, v j = t

theorem finite_rows (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (hb : Obstructed A w) :
    ∃ (B : Frame (Fintype.card ι) r) (v : Fin (Fintype.card ι) → ℝ),
      Function.Injective B.mulVec ∧ (∀ j, 0 < v j) ∧ Obstructed B v ∧
      (∑ j, v j) = ∑ i, w i := by
  classical
  let e := (Fintype.equivFin ι).symm
  let B := A.submatrix e id
  refine ⟨B,w ∘ e,?_,fun j => hw (e j),?_,Fintype.sum_equiv e _ _ (fun _ => rfl)⟩
  · intro x y he
    apply ha
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun he j
  intro S hs
  obtain ⟨x,hx,hg⟩ := hb (S.map e.toEmbedding) ((card_map _).trans hs)
  have he : cost B (w ∘ e) x = cost A w x := Fintype.sum_equiv e _ _ fun _ => rfl
  refine ⟨x,hx,?_⟩
  rw [gap,he]
  rw [gap,sum_map] at hg
  exact hg

theorem threshold_of_lost (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (hb : Obstructed A w) : Threshold r (∑ i, w i) :=
  ⟨_,finite_rows ha hw hb⟩

private theorem trim (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 ≤ w i)
    (hb : Boundary A w) (hz : ∀ i, w i = 0 → ∀ j, A i j = 0) :
    Threshold r (∑ i, w i) := by
  classical
  let S := univ.filter fun i => 0 < w i
  have hp (i : S) : 0 < w i.val := (mem_filter.mp i.property).2
  have hzero (i) (hi : i ∉ S) : w i = 0 :=
    le_antisymm (not_lt.mp fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)) (hw i)
  have he (x : Fin r → ℝ) (i) (hi : i ∉ S) : (A *ᵥ x) i = 0 := by
    simp [mulVec,dotProduct,hz i (hzero i hi)]
  have hi : Function.Injective (cut A S).mulVec := by
    intro x y h
    apply ha
    funext i
    by_cases h' : i ∈ S
    · exact congrFun h ⟨i,h'⟩
    rw [he x i h',he y i h']
  have hcut : Boundary (cut A S) (fun i => w i.val) := by
    intro T ht
    obtain ⟨x,y,hx,hy,hf⟩ := hb (T.image Subtype.val) (card_image_le.trans ht)
    refine ⟨x,fun i => y i.val,?_,?_,fun i hui => hf i.val (mem_image_of_mem _ hui)⟩
    · change (∑ i ∈ S.attach, ((A *ᵥ x) i.val)^2) = 1
      rw [sum_attach S (fun i => ((A *ᵥ x) i)^2),sum_subset (subset_univ S)
        (fun i _ hn => by rw [he x i hn,zero_pow (by decide : 2 ≠ 0)])]
      exact hx
    change (∑ i ∈ S.attach, (y i.val)^2) ≤ 1
    rw [sum_attach S (fun i => (y i)^2)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans hy
  obtain ⟨B,hB,hL⟩ := positive_boundary hi hp hcut
  have hs := threshold_of_lost hB hp hL
  have hu : (∑ i : S, w i.val) = ∑ i, w i :=
    (sum_attach S w).trans (sum_subset (subset_univ S) (fun i _ hn => hzero i hn))
  rwa [hu] at hs

theorem boundary_drop (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 ≤ w i)
    (hb : Boundary A w) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ r ∧ Threshold k (∑ i, w i) := by
  induction r with
  | zero =>
    obtain ⟨x,_,hx,_⟩ := hb ∅ (by simp)
    have hz : x = 0 := Subsingleton.elim _ _
    rw [hz,mulVec_zero,(sq_zero_iff _).mpr rfl] at hx
    exact (zero_ne_one hx).elim
  | succ r ih =>
    by_cases hz : ∀ i, w i = 0 → ∀ j, A i j = 0
    · exact ⟨r+1,by omega,le_rfl,trim ha hw hb hz⟩
    push Not at hz
    obtain ⟨i,hi,j,hj⟩ := hz
    obtain ⟨B,hB,hb'⟩ := drop_zero ha hb hi hj
    obtain ⟨k,hk,hl,he⟩ := ih hB hb'
    exact ⟨k,hk,hl.trans (Nat.le_succ _),he⟩

end RA18.Weight
