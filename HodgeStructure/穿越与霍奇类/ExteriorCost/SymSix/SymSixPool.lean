import SymSixActions

namespace SymCost

open Finset
open scoped Classical

variable {r D k : ℕ} {w : Common 6 3 r D k}

/-- Permutations act on one source pool and preserve multiplicities. -/
structure Uniform (w : Common 6 3 r D k) : Prop where
  perm : ∀ σ : Equiv.Perm (Fin 6), ∃ ρ : Equiv.Perm (Fin (2*D)),
    ∀ j, w.row (ρ j) = w.row j ∘ σ
  opp : ∃ ρ : Equiv.Perm (Fin (2*D)), ∀ j, w.row (ρ j) = -(w.row j)

noncomputable def population (w : Common 6 3 r D k) (p : Vec 6 → Prop) :=
  univ.filter (fun j => p (w.row j))

@[simp] theorem mem_population {j : Fin (2*D)} {p : Vec 6 → Prop} :
    j ∈ population w p ↔ p (w.row j) := by simp [population]

theorem same_card (ρ : Equiv.Perm (Fin (2*D))) (p q : Vec 6 → Prop)
    (h : ∀ i, p (w.row i) ↔ q (w.row (ρ i))) :
    #(population w p) = #(population w q) := by
  apply card_bijective ρ ρ.bijective
  simpa using h

theorem homogeneous_count {α : Type*} (w : Common 6 3 r D k) (L : Finset α)
    (p : Vec 6 → Prop) (f : α → Vec 6 → Prop)
    (hp : ∀ x, p x ↔ ∃ a ∈ L, f a x)
    (hu : ∀ x a b, f a x → f b x → a=b)
    (hm : ∀ a ∈ L, ∀ b ∈ L, #(population w (f a)) = #(population w (f b))) :
    ∃ m, #(population w p) = #L*m := by
  let t := fun a => population w (f a)
  have hd : (L : Set α).PairwiseDisjoint t := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro i h₁ h₂
    exact hab (hu (w.row i) a b (mem_population.mp h₁) (mem_population.mp h₂))
  have he : population w p=L.biUnion t := by ext;simp [t,hp]
  rw [he,card_biUnion hd]
  by_cases h : L.Nonempty
  · obtain ⟨a,ha⟩ := h
    exact ⟨#(t a),by rw [sum_eq_card_nsmul (fun j hj => hm j hj a ha),smul_eq_mul]⟩
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨0,by simp⟩

theorem centre_count (hw : Uniform w) : ∃ L, #(population w Central) = 20*L := by
  have he : #(cloud 6 3)=20 := by rw [cloud_size];decide
  rw [← he]
  apply homogeneous_count w _ _ (fun P x => aligned x P) (fun _ => Iff.rfl)
    (fun _ _ _ => aligned_unique)
  intro A ha B hb
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq A B
    ((cloud_iff.mp ha).trans (cloud_iff.mp hb).symm)
  obtain ⟨ρ,hρ⟩ := hw.perm σ.symm
  apply same_card ρ
  intro i
  rw [hρ,← hσ]
  exact aligned_move σ.symm

theorem rising_count (hw : Uniform w) : ∃ M, #(population w Rise) = 6*M := by
  have hx := homogeneous_count w (univ : Finset (Fin 6)) Rise (fun j x => High x j)
    (by intro x;simp [Rise]) (fun _ _ _ => unique_high)
  have hg (a : Fin 6) (_ : a ∈ univ) (b : Fin 6) (_ : b ∈ univ) :
      #(population w (fun x => High x a)) = #(population w (fun x => High x b)) := by
    let σ := Equiv.swap a b
    obtain ⟨ρ,hρ⟩ := hw.perm σ.symm
    apply same_card ρ
    intro i
    rw [hρ]
    simpa [σ] using (high_move (x:=w.row i) (i:=a) σ.symm)
  simpa using hx hg

theorem spike_count (hw : Uniform w) : ∃ M, #(population w Spike) = 12*M := by
  obtain ⟨ρ,hρ⟩ := hw.opp
  have hh : #(population w Rise) = #(population w Fall) := by
    apply same_card ρ
    intro i
    simp [Fall,hρ]
  have hu : population w Spike = population w Rise ∪ population w Fall := by
    ext;simp [spike_sign]
  have hd : Disjoint (population w Rise) (population w Fall) :=
    disjoint_left.mpr fun _ h₁ h₂ => excludes_both (mem_population.mp h₁) (mem_population.mp h₂)
  obtain ⟨M,hm⟩ := rising_count hw
  exact ⟨M,by rw [hu,card_union_of_disjoint hd,← hh,hm];omega⟩

theorem residual_orbit (hw : Uniform w) {i : Fin (2*D)}
    (h : i ∈ population w Residual) :
    HasSigns (w.row i) ((population w Residual).image w.row) := by
  have hh {i} (h : Residual (w.row i)) : HasPerms (w.row i) ((population w Residual).image w.row) := by
    intro σ
    obtain ⟨ρ,hρ⟩ := hw.perm σ
    exact mem_image.mpr ⟨ρ i,mem_population.mpr (by rw [hρ];exact residual_move h σ),hρ i⟩
  obtain ⟨ρ,hρ⟩ := hw.opp
  have he := mem_population.mp h
  refine ⟨hh he,?_⟩
  rw [← hρ]
  apply hh
  rw [hρ]
  exact residual_neg he

end SymCost
