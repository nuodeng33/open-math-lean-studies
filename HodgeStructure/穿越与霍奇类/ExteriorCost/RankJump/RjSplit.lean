import RjEscape

noncomputable section
namespace RankJump

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]

theorem good_split {x : Word ι} {r k l : ℕ}
    (hf : ¬outskirts r x) (h : wt x = k+l) (hk : 2*r ≤ k) (hl : 2*r ≤ l)
    (f g : Finset (Word ι)) (af : f.card ≤ r) (ag : g.card ≤ r) :
    ∃ a b, x = a+b ∧ wt a = k ∧ wt b = l ∧ a ∉ f ∧ b ∉ g := by
  obtain ⟨i,j,e,p,q⟩ := large_pair hf
  obtain ⟨z,zx⟩ := take_rest x (ray i (2*r)+ray j (2*r)) (by
    intro t
    rw [put]
    by_cases u : t = i
    · subst t
      simpa [ray,e] using p
    by_cases v : t = j
    · subst t
      simpa [ray,u] using q
    simp [ray,u,v])
  rw [zx,add_wt,add_wt,ray_wt,ray_wt] at h
  obtain ⟨a,b,ab,u,v⟩ := split_wt z (k-2*r) (l-2*r) (by omega)
  obtain ⟨s,hs,gs⟩ := avoid
    (fun t : Fin (2*r+1) => a + turn i j r t)
    (fun t : Fin (2*r+1) => b + turn j i r t)
    (fun _ _ w => turn_inj e r (add_left_cancel w))
    (fun _ _ w => turn_inj e.symm r (add_left_cancel w))
    f g (by rw [Fintype.card_fin]; omega)
  refine ⟨a + turn i j r s, b + turn j i r s, ?_, ?_, ?_, hs, gs⟩
  · rw [zx,ab,← twin i j r s,add_add_add_comm a b]
  · rw [add_wt,turn_wt]; omega
  · rw [add_wt,turn_wt]; omega

omit [Nonempty ι] [LinearOrder ι] in
theorem bound_wt (x : Word ι) (i : ι) : ofLex x i ≤ wt x :=
  Finset.single_le_sum (f := fun j => ofLex x j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

def sector (ι : Type) [Fintype ι] [LinearOrder ι] (k : ℕ) : Finset (Word ι) :=
  (Finset.univ.image (fun f : ι → Fin (k+1) => toLex (fun i => (f i).val))).filter
    (fun w => wt w = k)

omit [Nonempty ι] in
theorem mem_sector {x : Word ι} {k : ℕ} : x ∈ sector ι k ↔ wt x = k := by
  rw [sector,Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨Finset.mem_image.mpr ⟨fun i =>
    (⟨ofLex x i, Nat.lt_succ_of_le ((bound_wt x i).trans h.le)⟩ : Fin (k+1)),
      Finset.mem_univ _, rfl⟩, h⟩⟩

end RankJump
