import FirstPoleTiedOffset

/-! The constant slopes in the fourth through seventh rows and the equation independent of the two affine parameters. Integer clearing is retained. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 8500000


def onlyCodes (d : ℕ) (j : Fin 11) := (raw j).filter fun t => decide ((decode t).e 8=d)

theorem part_codes (d : ℕ) (j : Fin 11) : part d j=(onlyCodes d j).map decode := by
  unfold part terms onlyCodes
  generalize raw j=l
  induction l with
  | nil => rfl
  | cons u l ih =>
    by_cases h : (decode u).e 8=d <;> simp [h,ih]

variable {K : Type} [CommRing K]

theorem coeff00 (w : Fin 11 → K) :
    fragment 1 1 w 0 0=
      (972)*w 0^5*w 1+
      (14580)*w 0^2*w 1^3+
      (16200)*w 0^3*w 1*w 2+
      (-3240)*w 1^3*w 2+
      (-9720)*w 0*w 1*w 2^2+
      (54)*w 3*w 4+
      (8100)*w 0^3*w 1*w 5+
      (-1620)*w 1^3*w 5+
      (-9720)*w 0*w 1*w 2*w 5+
      (-1620)*w 0*w 1*w 5^2 := by
  have words : onlyCodes 0 0=[(69,972),(194,14580),(4163,16200),(4288,-3240),(8257,-9720),(17039360,54),(1073741891,8100),(1073742016,-1620),(1073745985,-9720),(2147483713,-1620)] := by decide +kernel
  rw [fragment_plain,part_codes,words]
  simp only [evalTerms,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,termEval_explicit]
  change ((972:ℤ):K)*w 0^5*w 1^1*w 2^0*w 3^0*w 4^0*w 5^0*w 6^0*w 7^0*w 8^0*w 9^0*w 10^0+(
    ((14580:ℤ):K)*w 0^2*w 1^3*w 2^0*w 3^0*w 4^0*w 5^0*w 6^0*w 7^0*w 8^0*w 9^0*w 10^0+(
    ((16200:ℤ):K)*w 0^3*w 1^1*w 2^1*w 3^0*w 4^0*w 5^0*w 6^0*w 7^0*w 8^0*w 9^0*w 10^0+(
    ((-3240:ℤ):K)*w 0^0*w 1^3*w 2^1*w 3^0*w 4^0*w 5^0*w 6^0*w 7^0*w 8^0*w 9^0*w 10^0+(
    ((-9720:ℤ):K)*w 0^1*w 1^1*w 2^2*w 3^0*w 4^0*w 5^0*w 6^0*w 7^0*w 8^0*w 9^0*w 10^0+(
    ((54:ℤ):K)*w 0^0*w 1^0*w 2^0*w 3^1*w 4^1*w 5^0*w 6^0*w 7^0*w 8^0*w 9^0*w 10^0+(
    ((8100:ℤ):K)*w 0^3*w 1^1*w 2^0*w 3^0*w 4^0*w 5^1*w 6^0*w 7^0*w 8^0*w 9^0*w 10^0+(
    ((-1620:ℤ):K)*w 0^0*w 1^3*w 2^0*w 3^0*w 4^0*w 5^1*w 6^0*w 7^0*w 8^0*w 9^0*w 10^0+(
    ((-9720:ℤ):K)*w 0^1*w 1^1*w 2^1*w 3^0*w 4^0*w 5^1*w 6^0*w 7^0*w 8^0*w 9^0*w 10^0+(
    ((-1620:ℤ):K)*w 0^1*w 1^1*w 2^0*w 3^0*w 4^0*w 5^2*w 6^0*w 7^0*w 8^0*w 9^0*w 10^0+0)))))))))=_
  push_cast
  ring

theorem coeff01 (w : Fin 11 → K) :
    fragment 1 1 w 1 0=
      0 := by
  have words : onlyCodes 1 0=[] := by decide +kernel
  rw [fragment_plain,part_codes,words]
  rfl

theorem coeff41 (w : Fin 11 → K) (hw : w 8=1) :
    fragment 1 1 w 1 4=
      (-3240)*w 0*w 1*w 5 := by
  have words : onlyCodes 1 4=[(281476050452545,-3240)] := by decide +kernel
  rw [fragment_plain,part_codes,words]
  simp only [evalTerms,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,termEval_explicit]
  change ((-3240:ℤ):K)*w 0^1*w 1^1*w 2^0*w 3^0*w 4^0*w 5^1*w 6^0*w 7^0*w 8^1*w 9^0*w 10^0+0=_
  rw [hw]
  push_cast
  ring

theorem coeff51 (w : Fin 11 → K) (hw : w 8=1) :
    fragment 1 1 w 1 5=
      (162)*w 9 := by
  have words : onlyCodes 1 5=[(18295873486192640,162)] := by decide +kernel
  rw [fragment_plain,part_codes,words]
  simp only [evalTerms,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,termEval_explicit]
  change ((162:ℤ):K)*w 0^0*w 1^0*w 2^0*w 3^0*w 4^0*w 5^0*w 6^0*w 7^0*w 8^1*w 9^1*w 10^0+0=_
  rw [hw]
  push_cast
  ring

theorem coeff61 (w : Fin 11 → K) (hw : w 8=1) :
    fragment 1 1 w 1 6=
      (6480)*w 0^2*w 1*w 5+
      (162)*w 10 := by
  have words : onlyCodes 1 6=[(281476050452546,6480),(1153202979583557632,162)] := by decide +kernel
  rw [fragment_plain,part_codes,words]
  simp only [evalTerms,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,termEval_explicit]
  change ((6480:ℤ):K)*w 0^2*w 1^1*w 2^0*w 3^0*w 4^0*w 5^1*w 6^0*w 7^0*w 8^1*w 9^0*w 10^0+(
    ((162:ℤ):K)*w 0^0*w 1^0*w 2^0*w 3^0*w 4^0*w 5^0*w 6^0*w 7^0*w 8^1*w 9^0*w 10^1+0)=_
  rw [hw]
  push_cast
  ring

theorem coeff71 (w : Fin 11 → K) (hw : w 8=1) :
    fragment 1 1 w 1 7=
      (-972)*w 0^5*w 1+
      (-14580)*w 0^2*w 1^3+
      (-16200)*w 0^3*w 1*w 2+
      (3240)*w 1^3*w 2+
      (9720)*w 0*w 1*w 2^2+
      (-54)*w 3*w 4+
      (-9720)*w 0^3*w 1*w 5+
      (6480)*w 0*w 1*w 2*w 5+
      (-324)*w 1*w 9+
      (-324)*w 0*w 10 := by
  have words : onlyCodes 1 7=[(281474976710725,-972),(281474976710850,-14580),(281474976714819,-16200),(281474976714944,3240),(281474976718913,9720),(281474993750016,-54),(281476050452547,-9720),(281476050456641,6480),(18295873486192704,-324),(1153202979583557633,-324)] := by decide +kernel
  rw [fragment_plain,part_codes,words]
  simp only [evalTerms,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,termEval_explicit]
  change ((-972:ℤ):K)*w 0^5*w 1^1*w 2^0*w 3^0*w 4^0*w 5^0*w 6^0*w 7^0*w 8^1*w 9^0*w 10^0+(
    ((-14580:ℤ):K)*w 0^2*w 1^3*w 2^0*w 3^0*w 4^0*w 5^0*w 6^0*w 7^0*w 8^1*w 9^0*w 10^0+(
    ((-16200:ℤ):K)*w 0^3*w 1^1*w 2^1*w 3^0*w 4^0*w 5^0*w 6^0*w 7^0*w 8^1*w 9^0*w 10^0+(
    ((3240:ℤ):K)*w 0^0*w 1^3*w 2^1*w 3^0*w 4^0*w 5^0*w 6^0*w 7^0*w 8^1*w 9^0*w 10^0+(
    ((9720:ℤ):K)*w 0^1*w 1^1*w 2^2*w 3^0*w 4^0*w 5^0*w 6^0*w 7^0*w 8^1*w 9^0*w 10^0+(
    ((-54:ℤ):K)*w 0^0*w 1^0*w 2^0*w 3^1*w 4^1*w 5^0*w 6^0*w 7^0*w 8^1*w 9^0*w 10^0+(
    ((-9720:ℤ):K)*w 0^3*w 1^1*w 2^0*w 3^0*w 4^0*w 5^1*w 6^0*w 7^0*w 8^1*w 9^0*w 10^0+(
    ((6480:ℤ):K)*w 0^1*w 1^1*w 2^1*w 3^0*w 4^0*w 5^1*w 6^0*w 7^0*w 8^1*w 9^0*w 10^0+(
    ((-324:ℤ):K)*w 0^0*w 1^1*w 2^0*w 3^0*w 4^0*w 5^0*w 6^0*w 7^0*w 8^1*w 9^1*w 10^0+(
    ((-324:ℤ):K)*w 0^1*w 1^0*w 2^0*w 3^0*w 4^0*w 5^0*w 6^0*w 7^0*w 8^1*w 9^0*w 10^1+0)))))))))=_
  rw [hw]
  push_cast
  ring

#print axioms part_codes
#print axioms coeff00
#print axioms coeff01
#print axioms coeff41
#print axioms coeff51
#print axioms coeff61
#print axioms coeff71
end
end MultiplicationBudget.BReflection.Balanced
