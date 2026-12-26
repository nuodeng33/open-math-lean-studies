import PhysicalMargin
/-! Raw upper and lower endpoint formula (7) at a strict miss. This works even
before stratifying the parameter space. -/
namespace MF25.ChapterSix.HistoryJets
open Set MF25.ChapterSix.Quartic Metric
noncomputable section
def movable (h : Upper) (η : ℝ) := { t : Upper × NormalLine | present t.1 t.2 ∧ upperSq h t.1 ≤ η^2 ∧ t.2.a≠0 }
def edge56 (h : Upper) (η b : ℝ) (t : Upper × NormalLine) (sign : ℝ) : ℝ :=
  (t.2.c-t.2.b*b)/t.2.a+sign*(Real.sqrt (η^2-upperSq h t.1)/|t.2.a|)
private theorem endpoint_segment_side {L U a δ : ℝ} (hd:0<δ) (hl:L≤U)
    (avoid : ∀ y∈Icc L U, δ≤|y-a|) : U≤a-δ ∨ a+δ≤L := by
  by_cases H : U≤a
  · left; have h := avoid U ⟨hl,le_rfl⟩
    rw [abs_of_nonpos (sub_nonpos.mpr H)] at h
    linarith
  · by_cases H' : a≤L
    · right; have h := avoid L ⟨le_rfl,hl⟩
      rw [abs_of_nonneg (sub_nonneg.mpr H')] at h
      linarith
    · have h := avoid a ⟨(lt_of_not_ge H').le,(lt_of_not_ge H).le⟩
      simp at h
      linarith
theorem actual_raw_endpoint_partition (h:Upper) (b η:ℝ) (hη:0≤η)
    (hm : η<eL56 (baseAt h b)) :
    ∃ a δ:ℝ, 0<δ ∧ ∃ S:Set (Upper×NormalLine), S⊆movable h η ∧
      (∀ t∈S, edge56 h η b t 1 ≤ a-δ) ∧
      (∀ t∈movable h η \ S, a+δ ≤ edge56 h η b t (-1)) ∧
      (S.Nonempty → (movable h η \ S).Nonempty →
       sSup ((fun t=>edge56 h η b t 1) '' S) <
       sInf ((fun t=>edge56 h η b t (-1)) '' (movable h η \ S))) := by
  obtain ⟨a,δ,hd,H⟩ := (actual_miss_iff_uniform_margin h b η hη).mp hm
  let S := {t ∈ movable h η | edge56 h η b t 1≤a-δ}
  have left (t) (ht:t∈S) : edge56 h η b t 1≤a-δ := ht.2
  have right (t) (ht:t∈movable h η \ S) : a+δ ≤ edge56 h η b t (-1) := by
    obtain ⟨k,s⟩ := t
    obtain ⟨⟨hp,hk,hs⟩,hn⟩ := ht
    let m := (s.c-s.b*b)/s.a
    let r := Real.sqrt (η^2-upperSq h k)
    let w := r/|s.a|
    have hw:0≤w := div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    have ha:|s.a|≤1 := by
      apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
      rw [sq_abs];nlinarith only [s.unit,sq_nonneg s.b]
    have bad : ∀ y∈Icc (m-w) (m+w), δ≤|y-a| := by
      intro y hy
      have it : intervalTest s y b r := by simpa only [intervalTest,ite_eq_right hs] using hy
      have he := (interval_iff ..).mp it
      have er := H k s hp hk
      have id : errLine s (a,b) = errLine s (y,b) + s.a*(a-y) := by unfold errLine; dsimp; ring
      have est := abs_add_le (errLine s (y,b)) (s.a*(a-y))
      rw [abs_mul,abs_sub_comm a y] at est
      have small := mul_le_of_le_one_left (abs_nonneg (y-a)) ha
      rw [id] at er
      change |errLine s (y,b)|≤r at he
      change r+δ< _ at er
      linarith
    have part := endpoint_segment_side hd (show m-w≤m+w by linarith) bad
    have hleft : ¬m+w≤a-δ := by
      intro Hx;apply hn
      exact ⟨⟨hp,hk,hs⟩, by simpa only [edge56,one_mul] using Hx⟩
    have rr := part.resolve_left hleft
    change a+δ ≤ m + (-1)*w
    linarith only [rr]
  refine ⟨a,δ,hd,S,fun _ ht=>ht.1,left,right,?_⟩
  intro hl hr
  apply lt_of_le_of_lt (csSup_le (hl.image _) (by rintro _ ⟨t,ht,rfl⟩;exact left t ht))
  exact lt_of_lt_of_le (by linarith : a-δ<a+δ) (le_csInf (hr.image _) (by rintro _ ⟨t,ht,rfl⟩;exact right t ht))
private theorem affine_endpoint (h:Upper) (η b₁ b₂ u v sign:ℝ) (t:Upper×NormalLine) (huv:u+v=1) :
    edge56 h η (u*b₁+v*b₂) t sign = u*edge56 h η b₁ t sign+v*edge56 h η b₂ t sign := by
  have e : v=1-u := by linarith
  rw [e]; unfold edge56; ring
/-- The two sides of (7) are respectively convex/concave for fixed lists,
wherever the stated real envelopes exist finitely. No uniform slope bound. -/
theorem fixed_partition_convex_concave (h:Upper) (η:ℝ) (S T:Set (Upper×NormalLine))
    (hS:S.Nonempty) (hT:T.Nonempty)
    (b₁ b₂ u v:ℝ) (hu:0≤u) (hv:0≤v) (huv:u+v=1)
    (hl₁:BddAbove ((fun t=>edge56 h η b₁ t 1) '' S))
    (hl₂:BddAbove ((fun t=>edge56 h η b₂ t 1) '' S))
    (hr₁:BddBelow ((fun t=>edge56 h η b₁ t (-1)) '' T))
    (hr₂:BddBelow ((fun t=>edge56 h η b₂ t (-1)) '' T)) :
    sSup ((fun t=>edge56 h η (u*b₁+v*b₂) t 1) '' S)
      ≤ u*sSup ((fun t=>edge56 h η b₁ t 1) '' S)+v*sSup ((fun t=>edge56 h η b₂ t 1) '' S) ∧
    u*sInf ((fun t=>edge56 h η b₁ t (-1)) '' T)+v*sInf ((fun t=>edge56 h η b₂ t (-1)) '' T)
      ≤ sInf ((fun t=>edge56 h η (u*b₁+v*b₂) t (-1)) '' T) := by
  constructor
  · apply csSup_le (hS.image _)
    rintro _ ⟨t,ht,rfl⟩
    dsimp only
    rw [affine_endpoint h η b₁ b₂ u v 1 t huv]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_csSup hl₁ (mem_image_of_mem _ ht)) hu)
      (mul_le_mul_of_nonneg_left (le_csSup hl₂ (mem_image_of_mem _ ht)) hv)
  · apply le_csInf (hT.image _)
    rintro _ ⟨t,ht,rfl⟩
    dsimp only
    rw [affine_endpoint h η b₁ b₂ u v (-1) t huv]
    exact add_le_add (mul_le_mul_of_nonneg_left (csInf_le hr₁ (mem_image_of_mem _ ht)) hu)
      (mul_le_mul_of_nonneg_left (csInf_le hr₂ (mem_image_of_mem _ ht)) hv)
#print axioms fixed_partition_convex_concave
#print axioms actual_raw_endpoint_partition
end
end MF25.ChapterSix.HistoryJets
