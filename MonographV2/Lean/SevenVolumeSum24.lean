namespace ChapterSixVolume
set_option autoImplicit false
def sum24 (f:Nat→Nat) : Nat := ((((((((((((((((((((((((0+f 1)+f 2)+f 3)+f 4)+f 5)+f 6)+f 7)+f 8)+f 9)+f 10)+f 11)+f 12)+f 13)+f 14)+f 15)+f 16)+f 17)+f 18)+f 19)+f 20)+f 21)+f 22)+f 23)+f 24)
theorem fold24 (f:Nat→Nat) : (List.range 24).foldl (fun acc m=>acc+f (m+1)) 0 = sum24 f := rfl
theorem sum24_congr (f g:Nat→Nat) (h1: f 1=g 1) (h2: f 2=g 2) (h3: f 3=g 3) (h4: f 4=g 4) (h5: f 5=g 5) (h6: f 6=g 6) (h7: f 7=g 7) (h8: f 8=g 8) (h9: f 9=g 9) (h10: f 10=g 10) (h11: f 11=g 11) (h12: f 12=g 12) (h13: f 13=g 13) (h14: f 14=g 14) (h15: f 15=g 15) (h16: f 16=g 16) (h17: f 17=g 17) (h18: f 18=g 18) (h19: f 19=g 19) (h20: f 20=g 20) (h21: f 21=g 21) (h22: f 22=g 22) (h23: f 23=g 23) (h24: f 24=g 24) : sum24 f=sum24 g := by
  unfold sum24
  exact (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (congr (congrArg Nat.add (rfl : (0:Nat)=0)) h1)) h2)) h3)) h4)) h5)) h6)) h7)) h8)) h9)) h10)) h11)) h12)) h13)) h14)) h15)) h16)) h17)) h18)) h19)) h20)) h21)) h22)) h23)) h24)
#print axioms sum24_congr
end ChapterSixVolume
