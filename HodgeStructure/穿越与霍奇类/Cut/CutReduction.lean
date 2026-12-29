import CutBound

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop} {t : ℕ}

theorem capped_align (h : Cap P t x) (g : SumBefore P t y)
    {n : ℕ} {z : ι → ℤ} (e : row x n z = 0) :
    ∃ w : ι → ℤ, row x n (fun i => 2*w i) = 0 ∧
                      row y n (fun i => 2*w i) = row y n z := by
  have go (hd : ∀ i, (2:ℤ) ∣ z i) :
      ∃ w : ι → ℤ, row x n (fun i => 2*w i) = 0 ∧
                        row y n (fun i => 2*w i) = row y n z := by
    choose w hw using hd
    have he : (fun i => 2*w i) = z := funext fun i => (hw i).symm
    exact ⟨w,by rw [he,e],by rw [he]⟩
  rcases lt_or_ge n t with hn|hn
  · rcases odd_or_even h.chains h.zeroSet e with he|⟨hp,ho⟩
    · exact go he
    choose w hw using ho
    have he : (fun i => 2*w i) = fun i => z i - 1 := funext fun i => (hw i).symm
    exact ⟨w,by rw [he,adjustRow _ _ (h.start hp n hn),e],
      by rw [he,adjustRow _ _ (g hp n hn)]⟩
  · exact go (beyond h hn e)

theorem passRelations (h : Cap P t x) (hy : ∀ i, Chain (y i))
    (g : SumBefore P t y) {n : ℕ} {z : ι → ℤ} (e : row x n z = 0) : row y n z = 0 := by
  induction n generalizing z with
  | zero =>
    obtain ⟨w,_,hg⟩ := capped_align h g e
    rw [←hg,baseRow hy]
  | succ n ih =>
    obtain ⟨w,hw,hg⟩ := capped_align h g e
    rw [twiceRow h.chains] at hw
    rw [←hg,twiceRow hy]
    exact ih hw

theorem closedJoint (hx : ∀ i, Chain (x i)) (hy : ∀ i, Chain (y i))
    {a c : G} {b d : H} (ha : Joint x y a b) (hc : Joint x y c d) :
    Joint x y (a+c) (b+d) := by
  obtain ⟨i,z,rfl,rfl⟩ := ha
  obtain ⟨j,w,rfl,rfl⟩ := hc
  refine ⟨i+j,(fun a => z a * 2^j)+(fun a => w a * 2^i),?_,?_⟩
  · rw [addRow,raiseRow hx,Nat.add_comm i j,raiseRow hx]
  · rw [addRow,raiseRow hy,Nat.add_comm i j,raiseRow hy]

theorem capUnique (hx : Cap P t x) (hy : ∀ i, Chain (y i))
    (g : SumBefore P t y) {a : G} {b c : H}
    (hb : Joint x y a b) (hc : Joint x y a c) : b = c := by
  obtain ⟨i,z,e,h⟩ := closedJoint hx.chains hy hb (joint_negative hc)
  rw [add_neg_cancel] at e
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg,h]; exact passRelations hx hy g e.symm)

end Dyad
