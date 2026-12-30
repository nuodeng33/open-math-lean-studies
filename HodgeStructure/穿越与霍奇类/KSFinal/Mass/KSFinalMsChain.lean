import KSFinalMsTop

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

theorem point (u : I→ℚ) (hu : ∀ i, u i≠0) (k : I)
    (x : Tensors I (n+2)) (h : fixed u x) (hz : x≠0)
    (hn : (n+2)%2=1) (hd : Fintype.card I<n+2) (r : ℕ)
    (hr : n+2=Fintype.card I+2*r) :
    ∃ π : Equiv.Perm (Fin (n+2)), first u (relabel π x)≠0 := by
  obtain ⟨p,q,hpq,he⟩ := rational_step u hu k x h hz hn hd r hr
  obtain ⟨π,hp,hq⟩ := send_two p q hpq
  refine ⟨π,fun hy => he ?_⟩
  funext t
  rw [← relabel_first u x t p q π hp hq,hy]
  rfl

/-- Every surviving branch has a legal continuation until the top degree,
    and all surviving terminal arrays are alternating and nonzero. -/
def reaches (u : I→ℚ) (d : ℕ) : (r : ℕ) → Tensors I (d+2*r) → Prop
  | 0, x => x≠0 ∧ topAlternating x
  | r+1, x =>
      (∃ π : Equiv.Perm (Fin (d+2*r+2)), first u (relabel π x)≠0) ∧
        ∀ π : Equiv.Perm (Fin (d+2*r+2)), first u (relabel π x)≠0 →
          reaches u d r (first u (relabel π x))

theorem descend (u : I→ℚ) (hu : ∀ i, u i≠0) (k : I) (hn : Fintype.card I%2=1)
    (r : ℕ) (x : Tensors I (Fintype.card I+2*r)) (h : fixed u x) (hz : x≠0) :
    reaches u (Fintype.card I) r x := by
  induction r with
  | zero =>
    rw [reaches]
    exact ⟨hz,top_alt u x h rfl (support u hu x h hn)⟩
  | succ r ih =>
    rw [reaches]
    refine ⟨point (n:=Fintype.card I+2*r) u hu k x h hz (by omega) (by omega) (r+1) rfl,?_⟩
    intro π hp
    exact ih _ (first_fixed u hu _ (relabel_fixed π u x h)) hp

theorem all_lengths (u : I→ℚ) (hu : ∀ i, u i≠0)
    (hn : Fintype.card I%2=1) (r : ℕ)
    (x : Tensors I (Fintype.card I+2*r)) (h : fixed u x) (hz : x≠0) :
    reaches u (Fintype.card I) r x := by
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card I by omega)
  exact descend u hu k hn r x h hz

end Mass
end
end KSFinal
