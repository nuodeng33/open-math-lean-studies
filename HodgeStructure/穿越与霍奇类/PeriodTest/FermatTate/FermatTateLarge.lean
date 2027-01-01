import FermatTateProfile

namespace FermatTate
noncomputable section

def Name (p : ℕ) : Prop := p = 4 ∨ (p.Prime ∧ 3 ≤ p)

theorem small_name {q : ℕ} (h : Name q) :
    q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 7 ∨ 11 ≤ q := by
  rcases h with e | ⟨hq,hlo⟩
  · omega
  by_cases H : 11 ≤ q
  · omega
  have hhi : q ≤ 10 := by omega
  interval_cases q <;> first | omega | exact False.elim (by revert hq; decide)

theorem upper_four {p : ℕ} {T : Finset ℕ} (h : Profile p T) :
    1 ≤ 4*cap p := by
  obtain ⟨m,hd,hc,_⟩ := h
  have hf := six_upper (m:=m) (a:=4*cap p/6) (fun i => by linarith [hc i])
  linarith [hd.unit]

theorem no_seven_at_large {p q : ℕ} {T : Finset ℕ} (h : Profile p T)
    (hp : 11 ≤ p) (hq : q ∈ T) (h7 : 7 ≤ q) : False := by
  obtain ⟨m,_,hc,_,ht,_⟩ := h
  have H : cap p ≤ 3/5 := (cap_decreases (by decide) hp).trans (by norm_num [cap])
  have hf := six_upper (m:=m) (a:=4*cap p/6) (fun i => by linarith [hc i])
  linarith [locus_six hp h7 (ht q hq (by omega))]

theorem no_four_five {p : ℕ} {T : Finset ℕ} (h : Profile p T)
    (hp : 11 ≤ p) (h4 : 4 ∈ T) (h5 : 5 ∈ T) : False := by
  obtain ⟨m,_,_,hc,ht,_⟩ := h
  have H : cap p ≤ 3/5 := (cap_decreases (by decide) hp).trans (by norm_num [cap])
  have hf := six_upper (m:=m) (a:=2*cap p/6) (fun i => by linarith [hc h4 i])
  linarith [locus_two le_rfl (ht 5 h5 le_rfl)]

theorem at_least_seventeen {p : ℕ} {T : Finset ℕ} (h : Profile p T)
    (hn : ∀ q ∈ T, Name q) (hp : 17 ≤ p) : T ⊆ {3} := by
  intro q hq
  have H : cap p ≤ 3/8 := (cap_decreases (by decide) hp).trans (by norm_num [cap])
  obtain ⟨m,hd,hc,he,ht,_⟩ := h
  rcases small_name (hn q hq) with e|e|e
  · exact Finset.mem_singleton.mpr e
  · subst q
    have hf := six_upper (m:=m) (a:=2*cap p/6) (fun i => by linarith [he hq i])
    linarith [hd.unit]
  · have q5 : 5 ≤ q := by omega
    have hf := six_upper (m:=m) (a:=4*cap p/6) (fun i => by linarith [hc i])
    linarith [locus_two q5 (ht q hq q5)]

theorem at_thirteen {T : Finset ℕ} (h : Profile 13 T) : 5 ∉ T := by
  intro h5
  obtain ⟨m,_,hc,_,ht,_,hs,_⟩ := h
  have h13 : cap 13 = 1/2 := by norm_num [cap]
  have E := locus_two le_rfl (ht 5 h5 le_rfl)
  have h1 : ∀ i, m i ≤ 1/3 := fun i => by linarith [hc i]
  exact exclude_thirteen (hs rfl h5 (cap_attained h1 (by linarith)))

theorem at_twenty_three {T : Finset ℕ} (h : Profile 23 T)
    (hn : ∀ q ∈ T, Name q) : False := by
  have ht := at_least_seventeen h hn (by decide)
  obtain ⟨m,hd,hc,_,_,hs,_⟩ := h
  have h23 : cap 23 = 3/11 := by norm_num [cap]
  have h1 : ∀ i, m i ≤ 2/11 := fun i => by linarith [hc i]
  rcases hs rfl ht with e | ⟨b,hb,he⟩
  · exact exclude_twenty_three h1 hd.unit e
  · linarith [six_upper h1,he.unit]


def Funnel (p : ℕ) (T : Finset ℕ) : Prop :=
  (p = 11 ∧ (T ⊆ {3,4} ∨ T ⊆ {3,5})) ∨
  (p = 13 ∧ T ⊆ {3,4}) ∨
  ((p = 17 ∨ p = 19) ∧ T ⊆ {3})

theorem big_prime {p : ℕ} {T : Finset ℕ}
    (hp : 11 ≤ p) (hn : Name p) (h : Profile p T) :
    p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
  have hb : p ≤ 25 := by
    by_contra! H
    have he : cap p ≤ 6/25 := (cap_decreases (r:=26) (by decide) (by omega : 26 ≤ p)).trans (by norm_num [cap])
    linarith [upper_four h]
  have hq : p.Prime := by rcases hn with e|e; omega; exact e.1
  interval_cases p <;> first | omega | exact False.elim (by revert hq; decide)

theorem large_profile {p : ℕ} {T : Finset ℕ} (h : Profile p T)
    (hn : ∀ q ∈ T, Name q) (hp : 11 ≤ p) (hpn : Name p) : Funnel p T := by
  have small (q) (hq : q ∈ T) : q = 3 ∨ q = 4 ∨ q = 5 := by
    have he : ¬ 7 ≤ q := no_seven_at_large h hp hq
    have hs := small_name (hn q hq)
    omega
  rcases big_prime hp hpn h with e|e|e|e|e <;> subst p
  · refine Or.inl ⟨rfl,?_⟩
    by_cases h4 : 4 ∈ T
    · left
      intro q hq
      rcases small q hq with rfl | rfl | rfl
      · simp
      · simp
      · exact (no_four_five h hp h4 hq).elim
    · right
      intro q hq
      rcases small q hq with rfl | rfl | rfl
      · simp
      · exact (h4 hq).elim
      · simp
  · refine Or.inr (Or.inl ⟨rfl,?_⟩)
    intro q hq
    rcases small q hq with rfl|rfl|rfl
    · simp
    · simp
    · exact (at_thirteen h hq).elim
  · exact Or.inr (Or.inr ⟨Or.inl rfl,at_least_seventeen h hn le_rfl⟩)
  · exact Or.inr (Or.inr ⟨Or.inr rfl,at_least_seventeen h hn (by decide)⟩)
  · exact (at_twenty_three h hn).elim

end
end FermatTate
