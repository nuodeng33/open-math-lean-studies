import ParityHeaderStrips
/-! The split only bounds peak kernel reduction cost. All blocks together cover both orientations at n=1,…,827. -/
namespace MAIS.CoinLine.Parity.SingleTail.Neutral
set_option maxRecDepth 4096

set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 32768
private theorem rowsJoin {s : Bool} {a m n : ℕ}
    (hl : rows test s a m = true) (hr : rows test s (a+m) n = true) :
    rows test s a (m+n) = true := by
  unfold rows at *
  rw [←List.range'_append_1,List.all_append,hl,hr]
  rfl
private theorem c0_0 : rows test false 1 7 = true := by decide +kernel
private theorem c0_7 : rows test false 8 3 = true := by decide +kernel
private theorem c0_10 : rows test false 11 1 = true := by decide +kernel
private theorem c0_11 : rows test false 12 1 = true := by decide +kernel
private theorem c0_12 : rows test false 13 3 = true := by decide +kernel
private theorem c0_15 : rows test false 16 3 = true := by decide +kernel
private theorem c0_18 : rows test false 19 8 = true := by decide +kernel
private theorem c0_26 : rows test false 27 4 = true := by decide +kernel
private theorem c0_30 : rows test false 31 1 = true := by decide +kernel
private theorem c0_31 : rows test false 32 9 = true := by decide +kernel
private theorem c0_40 : rows test false 41 6 = true := by decide +kernel
private theorem c0_46 : rows test false 47 7 = true := by decide +kernel
private theorem c0_53 : rows test false 54 1 = true := by decide +kernel
private theorem c0_54 : rows test false 55 9 = true := by decide +kernel
private theorem c0_63 : rows test false 64 5 = true := by decide +kernel
private theorem c0_68 : rows test false 69 7 = true := by decide +kernel
private theorem c0_75 : rows test false 76 14 = true := by decide +kernel
private theorem c0_89 : rows test false 90 20 = true := by decide +kernel
private theorem c0_109 : rows test false 110 1 = true := by decide +kernel
private theorem c0_110 : rows test false 111 11 = true := by decide +kernel
private theorem c0_121 : rows test false 122 43 = true := by decide +kernel
private theorem c0_164 : rows test false 165 62 = true := by decide +kernel
private theorem c0_226 : rows test false 227 1 = true := by decide +kernel
private theorem c0_227 : rows test false 228 80 = true := by decide +kernel
private theorem c0_307 : rows test false 308 80 = true := by decide +kernel
private theorem c0_387 : rows test false 388 80 = true := by decide +kernel
private theorem c0_467 : rows test false 468 80 = true := by decide +kernel
private theorem c0_547 : rows test false 548 80 = true := by decide +kernel
private theorem c0_627 : rows test false 628 80 = true := by decide +kernel
private theorem c0_707 : rows test false 708 80 = true := by decide +kernel
private theorem c0_787 : rows test false 788 40 = true := by decide +kernel

theorem rows_false : rows test false 1 827 = true :=
  (rowsJoin (a:=1) (m:=68) (n:=759)
  (rowsJoin (a:=1) (m:=26) (n:=42)
  (rowsJoin (a:=1) (m:=11) (n:=15)
  (rowsJoin (a:=1) (m:=7) (n:=4) c0_0
  (rowsJoin (a:=8) (m:=3) (n:=1) c0_7 c0_10))
  (rowsJoin (a:=12) (m:=4) (n:=11)
  (rowsJoin (a:=12) (m:=1) (n:=3) c0_11 c0_12)
  (rowsJoin (a:=16) (m:=3) (n:=8) c0_15 c0_18)))
  (rowsJoin (a:=27) (m:=20) (n:=22)
  (rowsJoin (a:=27) (m:=5) (n:=15)
  (rowsJoin (a:=27) (m:=4) (n:=1) c0_26 c0_30)
  (rowsJoin (a:=32) (m:=9) (n:=6) c0_31 c0_40))
  (rowsJoin (a:=47) (m:=8) (n:=14)
  (rowsJoin (a:=47) (m:=7) (n:=1) c0_46 c0_53)
  (rowsJoin (a:=55) (m:=9) (n:=5) c0_54 c0_63))))
  (rowsJoin (a:=69) (m:=159) (n:=600)
  (rowsJoin (a:=69) (m:=42) (n:=117)
  (rowsJoin (a:=69) (m:=21) (n:=21)
  (rowsJoin (a:=69) (m:=7) (n:=14) c0_68 c0_75)
  (rowsJoin (a:=90) (m:=20) (n:=1) c0_89 c0_109))
  (rowsJoin (a:=111) (m:=54) (n:=63)
  (rowsJoin (a:=111) (m:=11) (n:=43) c0_110 c0_121)
  (rowsJoin (a:=165) (m:=62) (n:=1) c0_164 c0_226)))
  (rowsJoin (a:=228) (m:=320) (n:=280)
  (rowsJoin (a:=228) (m:=160) (n:=160)
  (rowsJoin (a:=228) (m:=80) (n:=80) c0_227 c0_307)
  (rowsJoin (a:=388) (m:=80) (n:=80) c0_387 c0_467))
  (rowsJoin (a:=548) (m:=160) (n:=120)
  (rowsJoin (a:=548) (m:=80) (n:=80) c0_547 c0_627)
  (rowsJoin (a:=708) (m:=80) (n:=40) c0_707 c0_787)))))
#print axioms rows_false

private theorem c1_0 : rows test true 1 13 = true := by decide +kernel
private theorem c1_13 : rows test true 14 2 = true := by decide +kernel
private theorem c1_15 : rows test true 16 1 = true := by decide +kernel
private theorem c1_16 : rows test true 17 14 = true := by decide +kernel
private theorem c1_30 : rows test true 31 5 = true := by decide +kernel
private theorem c1_35 : rows test true 36 7 = true := by decide +kernel
private theorem c1_42 : rows test true 43 2 = true := by decide +kernel
private theorem c1_44 : rows test true 45 15 = true := by decide +kernel
private theorem c1_59 : rows test true 60 8 = true := by decide +kernel
private theorem c1_67 : rows test true 68 4 = true := by decide +kernel
private theorem c1_71 : rows test true 72 80 = true := by decide +kernel
private theorem c1_151 : rows test true 152 80 = true := by decide +kernel
private theorem c1_231 : rows test true 232 80 = true := by decide +kernel
private theorem c1_311 : rows test true 312 80 = true := by decide +kernel
private theorem c1_391 : rows test true 392 80 = true := by decide +kernel
private theorem c1_471 : rows test true 472 80 = true := by decide +kernel
private theorem c1_551 : rows test true 552 80 = true := by decide +kernel
private theorem c1_631 : rows test true 632 80 = true := by decide +kernel
private theorem c1_711 : rows test true 712 80 = true := by decide +kernel
private theorem c1_791 : rows test true 792 36 = true := by decide +kernel

theorem rows_true : rows test true 1 827 = true :=
  (rowsJoin (a:=1) (m:=71) (n:=756)
  (rowsJoin (a:=1) (m:=35) (n:=36)
  (rowsJoin (a:=1) (m:=15) (n:=20)
  (rowsJoin (a:=1) (m:=13) (n:=2) c1_0 c1_13)
  (rowsJoin (a:=16) (m:=1) (n:=19) c1_15
  (rowsJoin (a:=17) (m:=14) (n:=5) c1_16 c1_30)))
  (rowsJoin (a:=36) (m:=9) (n:=27)
  (rowsJoin (a:=36) (m:=7) (n:=2) c1_35 c1_42)
  (rowsJoin (a:=45) (m:=15) (n:=12) c1_44
  (rowsJoin (a:=60) (m:=8) (n:=4) c1_59 c1_67))))
  (rowsJoin (a:=72) (m:=400) (n:=356)
  (rowsJoin (a:=72) (m:=160) (n:=240)
  (rowsJoin (a:=72) (m:=80) (n:=80) c1_71 c1_151)
  (rowsJoin (a:=232) (m:=80) (n:=160) c1_231
  (rowsJoin (a:=312) (m:=80) (n:=80) c1_311 c1_391)))
  (rowsJoin (a:=472) (m:=160) (n:=196)
  (rowsJoin (a:=472) (m:=80) (n:=80) c1_471 c1_551)
  (rowsJoin (a:=632) (m:=80) (n:=116) c1_631
  (rowsJoin (a:=712) (m:=80) (n:=36) c1_711 c1_791)))))
#print axioms rows_true


end MAIS.CoinLine.Parity.SingleTail.Neutral
