import OddTilt

noncomputable section
namespace OddCube
variable {V W : Type}

variable {d i : ℕ} {ε : ℝ}

theorem cornerUp {a : ℝ} (h : 0 ≤ a ∧ a ≤ 1) :
    corner a 1 := ⟨h.1,h.2,zero_le_one,le_rfl,.inr rfl⟩

theorem cornerDn {a : ℝ} (h : 0 ≤ a ∧ a ≤ 1) :
    corner 1 (1-a) := ⟨zero_le_one,le_rfl,sub_nonneg.mpr h.2,sub_le_self _ h.1,.inl rfl⟩

theorem pathTwo {j : Fin d} {f : Co (Cube d)} (hj : j.val = i+1) (he : 0 < ε)
    (hc : ∀ l, Tiny ε (i+1) l → delta f l = false) :
    Slide (Tiny ε i) f (tilt j 0 1) (tilt j 1 0) := by
  obtain ⟨n,t,h0,h1,ht,hr⟩ := sample he
  have e : |(1:ℝ)-1| ≤ ε := by simpa using he.le
  have hup := slideSeq (D:=Tiny ε i) hc (fun m => tilt j (t m) 1) n (by
    intro m hm
    exact tiltNear hj he.le (cornerUp (ht _ hm.le)) (cornerUp (ht _ hm)) (hr _) e)
  have hdn := slideSeq (D:=Tiny ε i) hc (fun m => tilt j 1 (1-t m)) n (by
    intro m hm
    refine tiltNear hj he.le (cornerDn (ht _ hm.le)) (cornerDn (ht _ hm)) e ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hr m)
  rw [h0,h1] at hup hdn
  rw [sub_zero,sub_self] at hdn
  exact slideTrans hup hdn

theorem tiltStart {j : Fin d} (hj : j.val = i+1) {x : Cube d}
    (hx : Shell i x) : tilt j 0 1 x = x := by
  funext k
  unfold tilt
  split
  · rename_i he
    exact (hx.2.2 _ (by rw [he,hj]; omega)).symm
  · exact clipFull (hx.1 _)

def pole (j : Fin d) : Cube d := fun k => if k=j then 1 else 0

theorem tiltEnd (j : Fin d) (x : Cube d) : tilt j 1 0 x = pole j := by
  funext k
  simp [tilt,pole,clipZero]

theorem contracts (f : Co (Cube d)) (hi : i+1 < d) (he : 0 < ε) :
    Settles (Tiny ε i) (Tiny ε (i+1)) f := by
  intro hc
  let j : Fin d := ⟨i+1,hi⟩
  obtain ⟨p,hp⟩ := pathTwo (j:=j) rfl he hc
  refine ⟨pole j,p,fun l hl => ?_⟩
  have h1 : l.map (tilt j 0 1) = l.map id := by
    exact List.map_congr_left fun x hx => tiltStart (j:=j) rfl (hl.1 _ hx)
  have h2 : tilt j 1 0 = (fun _ => pole j) := funext (tiltEnd j)
  rw [hp _ hl,h1,h2]

end OddCube
