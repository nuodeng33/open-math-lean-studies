module

public import FixedXC.SpatialWeakGrid

/-! One endpoint chart on the paraboloid grid has at most 12N
distinct points, independent of its length and ordering. The proof
assigns each point to one of the first hits on an axis-parallel line. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Spatial.Grid

open scoped Classical

variable {N m t : ℕ} {e : Fin m → Index N} {l u : Fin m}

private def zone (x a : Fin N) : Fin 3 := if x < a then 0 else if x = a then 1 else 2

private theorem zone_eq (x y a : Fin N) (he : zone x a = zone y a)
    (h₁ : ¬ Inside x y a) (h₂ : ¬ Inside y x a) : x = y := by
  unfold Inside at h₁ h₂
  unfold zone at he
  split_ifs at he <;> omega

private def firstHits (S : Finset (Index N)) (X Y : Index N → Fin N) (a : Fin N) :
    Finset (Index N) :=
  S.filter fun v => ¬ ∃ w ∈ S, Y w = Y v ∧ Inside (X v) (X w) a

private theorem first_card (S : Finset (Index N)) (X Y : Index N → Fin N) (a : Fin N)
    (hxy : ∀ p q, X p = X q → Y p = Y q → p = q) :
    (firstHits S X Y a).card ≤ 3*N := by
  let c (v : Index N) := (zone (X v) a,Y v)
  have hinj : Set.InjOn c (firstHits S X Y a) := by
    intro p hp q hq he
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp hq
    have h : Y p = Y q := congrArg Prod.snd he
    apply hxy p q _ h
    exact zone_eq _ _ _ (congrArg Prod.fst he) (fun h₁ => hp' ⟨q,hq,h.symm,h₁⟩)
      (fun h₂ => hq' ⟨p,hp,h,h₂⟩)
  rw [← Finset.card_image_of_injOn hinj]
  simpa using Finset.card_le_univ ((firstHits S X Y a).image c)

private def visible (S : Finset (Index N)) (a : Index N) :=
  firstHits S Prod.fst Prod.snd a.1 ∪ firstHits S Prod.snd Prod.fst a.2

private theorem visible_card (S : Finset (Index N)) (a : Index N) :
    (visible S a).card ≤ 6*N := by
  have h₁ := first_card S Prod.fst Prod.snd a.1 (fun _ _ h h' => Prod.ext h h')
  have h₂ := first_card S Prod.snd Prod.fst a.2 (fun _ _ h h' => Prod.ext h' h)
  exact (Finset.card_union_le _ _).trans (by omega)

private theorem hidden_of_not_visible {S : Finset (Index N)} {p a : Index N}
    (hp : p ∈ S) (hv : p ∉ visible S a) : Hidden S p a := by
  have h₁ : p ∉ firstHits S Prod.fst Prod.snd a.1 := fun h => hv (Finset.mem_union_left _ h)
  have h₂ : p ∉ firstHits S Prod.snd Prod.fst a.2 := fun h => hv (Finset.mem_union_right _ h)
  simp only [firstHits,Finset.mem_filter,hp,true_and,not_not] at h₁ h₂
  obtain ⟨q,hq,he,h⟩ := h₁
  obtain ⟨r,hr,he',h'⟩ := h₂
  exact ⟨⟨q.1,by rw [← he]; exact hq,h⟩,⟨r.2,by rw [← he']; exact hr,h'⟩⟩

theorem hidden_pair_of_large (hl : 12*N < (Finset.univ.image e).card) (l u : Fin m) :
    ∃ i : Fin m, Hidden (Finset.univ.image e) (e i) (e l) ∧
      Hidden (Finset.univ.image e) (e i) (e u) := by
  let S := Finset.univ.image e
  have hb : (visible S (e l) ∪ visible S (e u)).card < S.card :=
    lt_of_le_of_lt ((Finset.card_union_le _ _).trans
      (add_le_add (visible_card _ _) (visible_card _ _))) (by unfold S; omega)
  obtain ⟨p,hp,h⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨i,hidden_of_not_visible hp (fun h₁ => h (Finset.mem_union_left _ h₁)),
    hidden_of_not_visible hp (fun h₂ => h (Finset.mem_union_right _ h₂))⟩

theorem card_splits (h : SplitsAt (lift ∘ e) l u) : (Finset.univ.image e).card ≤ 12*N := by
  by_contra! hbad
  obtain ⟨_,hx,hy⟩ := hidden_pair_of_large hbad l u
  exact no_split hx hy h

theorem card_ends (hl : l.val = 0) (hu : u.val+1 = m)
    (h : EndSigns (lift ∘ e) l u) : (Finset.univ.image e).card ≤ 12*N := by
  by_contra! hbad
  obtain ⟨_,hx,hy⟩ := hidden_pair_of_large hbad l u
  exact no_signs hl hu hx hy h

theorem card_weak (h : WeakOrder (lift ∘ e)) : (Finset.univ.image e).card ≤ 12*N := by
  by_cases hm : 0 < m
  · exact card_ends (l := ⟨0,hm⟩) (u := ⟨m-1,by omega⟩) rfl
      (by change m-1+1 = m; omega) (h.endSigns (by decide : Odd 3) _ _)
  obtain rfl : m = 0 := by omega
  simp

end FixedXC.Spatial.Grid
