module

public import RankCompetition.NR01.GaleEightMenu

/-! Fifteen eight-label lists. The hint proposes a list and a rotation or
reflection. Each proposal used by the classification is checked. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

def book8 : ℕ → Roster
  | 0 => ⟨20,18,0x1309248a190a58291448c451c0c86226128701c0d⟩
  | 1 => ⟨24,18,0x1289248a3114892a148a24c251246832188b05429⟩
  | 2 => ⟨26,17,0x9448a3112832a1449849218c05829118581c07⟩
  | 3 => ⟨28,17,0x9248a29128642948a24a249188a30150a44c25⟩
  | 4 => ⟨36,18,0x160a8512850c85381a0c46123114682c0b0541c0d⟩
  | 5 => ⟨38,17,0xb0542850a83381a0c245218d0642a0a84c180b⟩
  | 6 => ⟨42,17,0xa450a311283321849849218c04c1c0c84c1c07⟩
  | 7 => ⟨42,18,0x160a450a31128338190c24c2490c64260c04c1c07⟩
  | 8 => ⟨42,17,0xb052285128338190c249218e064260c84c1807⟩
  | 9 => ⟨42,20,0x50a31128338190c24c2490c70321307032130701d60a4⟩
  | 10 => ⟨42,18,0x160a450a3112833013092431c0c84c1c0c84c1c07⟩
  | 11 => ⟨44,17,0xa250a29128642988c24a249188a300d0642c15⟩
  | 12 => ⟨44,18,0x160a250a291286429c0c461251248c451a0602c15⟩
  | 13 => ⟨44,20,0x50a291286429c0c461251248c451c0d034190b05560a2⟩
  | 14 => ⟨44,18,0x160a250a29128538188c24a2491470340d0642a06⟩
  | _ => ⟨0,0,0⟩

def hint8 (s t : ℕ) : ℕ :=
  match s with
  | 24 => 32
  | 26 => if (0x8000000000000000800000000000 : ℕ).testBit t then 64 else 12
  | 28 => if (0xcc00000000000000cc0000000000 : ℕ).testBit t then 96 else 37
  | 36 => 128
  | 38 => if (0x8000000000000000800000000000000 : ℕ).testBit t then 160 else 131
  | 40 => 15
  | 41 => if (0x40000000000000004000000000000000 : ℕ).testBit t then 77 else 1
  | 42 => if (0x800000000000000000000000 : ℕ).testBit t then 320 else
      if (0x8000000000000000800000000000 : ℕ).testBit t then 192 else
      if (0x40000000000000004000000000000000 : ℕ).testBit t then 205 else
      if (0x800000000000000080000000000000 : ℕ).testBit t then 224 else
      if (0x20000000000000002000000000000000 : ℕ).testBit t then 237 else
      if (0x8000000000000000800000000000000 : ℕ).testBit t then 256 else 288
  | 44 => if (0x20000000000000002000000000000000 : ℕ).testBit t then 448 else
      if (0xc000000000000000c0000000000000 : ℕ).testBit t then 384 else
      if (0xcc0000000000000000000000 : ℕ).testBit t then 393 else
      if (0xcc00000000000000cc0000000000 : ℕ).testBit t then 352 else 416
  | 49 => if (0x44004400000000004400440000000000 : ℕ).testBit t then 100 else 33
  | 50 => if (0x880000000000000000000000 : ℕ).testBit t then 452 else
      if (0x800000000000000080000000000000 : ℕ).testBit t then 461 else
      if (0x20002000000000002000200000000000 : ℕ).testBit t then 397 else
      if (0x44004400000000004400440000000000 : ℕ).testBit t then 356 else 420
  | 52 => if (0xc00000000000000000000000 : ℕ).testBit t then 463 else
      if (0x20002000000000002000200000000000 : ℕ).testBit t then 390 else
      if (0xc000000000000000c0000000000000 : ℕ).testBit t then 399 else
      if (0xc000c00000000000c000c0000000000 : ℕ).testBit t then 358 else 422
  | 53 => if (0x800000000000000000000000 : ℕ).testBit t then 65 else 13
  | 54 => if (0xa00000000000000000000000 : ℕ).testBit t then 163 else 134
  | 56 => if (0xc000c00000000000c000c0000000000 : ℕ).testBit t then 102 else 35
  | 57 => if (0xa0a000000000000000000000 : ℕ).testBit t then 97 else 38
  | 58 => if (0x808000000000000000000000 : ℕ).testBit t then 74 else 6
  | 70 => if (0x8000800000000000000000000000000 : ℕ).testBit t then 70 else 10
  | 73 => if (0x40004000000000000000000000000000 : ℕ).testBit t then 166 else 129
  | 74 => if (0x800000000000000000000000000000 : ℕ).testBit t then 326 else
      if (0x800000000000000000000000 : ℕ).testBit t then 331 else
      if (0x8000800000000000000000000000000 : ℕ).testBit t then 198 else
      if (0x8000800000000000 : ℕ).testBit t then 203 else
      if (0x20002000000000000000000000000000 : ℕ).testBit t then 230 else
      if (0x40004000000000000000000000000000 : ℕ).testBit t then 262 else 294
  | 76 => if (0xc00000000000000000000000000000 : ℕ).testBit t then 450 else
      if (0x20002000000000000000000000000000 : ℕ).testBit t then 459 else
      if (0xcc0000000000000000000000 : ℕ).testBit t then 386 else
      if (0xcc00cc0000000000 : ℕ).testBit t then 354 else 418
  | 77 => if (0x800000000000000000000000000000 : ℕ).testBit t then 161 else 132
  | 78 => if (0xa00000000000000000000000000000 : ℕ).testBit t then 72 else 4
  | 81 => if (0x44000000000000000000000000000000 : ℕ).testBit t then 68 else 8
  | 82 => if (0x20000000000000000000000000000000 : ℕ).testBit t then 324 else
      if (0x800000000000000000000000000000 : ℕ).testBit t then 329 else
      if (0x44000000000000000000000000000000 : ℕ).testBit t then 196 else
      if (0x8800000000000000000000000000 : ℕ).testBit t then 201 else
      if (0x880000000000000000000000 : ℕ).testBit t then 233 else
      if (0x8800000000000000 : ℕ).testBit t then 260 else 292
  | 83 => if (0x20000000000000000000000000000000 : ℕ).testBit t then 78 else 2
  | 84 => if (0x20000000000000000000000000000000 : ℕ).testBit t then 335 else
      if (0xc000000000000000 : ℕ).testBit t then 194 else
      if (0xc000000000000000000000000000000 : ℕ).testBit t then 207 else
      if (0xc00000000000000000000000 : ℕ).testBit t then 226 else
      if (0xc00000000000000000000000000000 : ℕ).testBit t then 239 else
      if (0xc000000000000000000000000000 : ℕ).testBit t then 258 else 290
  | 85 => if (0x800000000000000000000000 : ℕ).testBit t then 193 else
      if (0x20000000000000000000000000000000 : ℕ).testBit t then 206 else
      if (0x8000000000000000000000000000 : ℕ).testBit t then 225 else
      if (0x8000000000000000000000000000000 : ℕ).testBit t then 238 else
      if (0x800000000000000000000000000000 : ℕ).testBit t then 257 else
      if (0x80000000000000000000000000000000 : ℕ).testBit t then 289 else
      if (0x8000000000000000 : ℕ).testBit t then 321 else 334
  | 86 => if (0x40000000000000000000000000000000 : ℕ).testBit t then 323 else
      if (0x8000000000000000000000000000000 : ℕ).testBit t then 328 else
      if (0xa00000000000000000000000000000 : ℕ).testBit t then 200 else
      if (0xa000000000000000 : ℕ).testBit t then 227 else
      if (0xa000000000000000000000000000 : ℕ).testBit t then 232 else
      if (0xa00000000000000000000000 : ℕ).testBit t then 259 else 291
  | 88 => if (0xc000000000000000000000000000000 : ℕ).testBit t then 79 else 3
  | 89 => if (0x8000000000000000000000000000000 : ℕ).testBit t then 449 else
      if (0xa000000000000000000000000000 : ℕ).testBit t then 385 else
      if (0x40400000000000000000000000000000 : ℕ).testBit t then 458 else
      if (0xa0a000000000000000000000 : ℕ).testBit t then 353 else
      if (0xa0a0000000000000 : ℕ).testBit t then 394 else 417
  | 90 => if (0x8000000000000000000000000000000 : ℕ).testBit t then 325 else
      if (0x8000000000000000000000000000 : ℕ).testBit t then 330 else
      if (0x20200000000000000000000000000000 : ℕ).testBit t then 197 else
      if (0x808000000000000000000000 : ℕ).testBit t then 202 else
      if (0x40400000000000000000000000000000 : ℕ).testBit t then 229 else
      if (0x8080000000000000 : ℕ).testBit t then 234 else 293
  | 92 => if (0x20200000000000000000000000000000 : ℕ).testBit t then 69 else 9
  | 98 => if (0x8800000000000000000000000000 : ℕ).testBit t then 73 else 5
  | 99 => if (0x20200000202000000000000000000000 : ℕ).testBit t then 101 else 34
  | 100 => if (0xc000000000000000000000000000 : ℕ).testBit t then 162 else 133
  | 101 => if (0x8000000000000000000000000000 : ℕ).testBit t then 462 else
      if (0x8000000080000000000000000000000 : ℕ).testBit t then 398 else
      if (0x8080000000000000 : ℕ).testBit t then 453 else
      if (0x20200000202000000000000000000000 : ℕ).testBit t then 357 else
      if (0x40400000404000000000000000000000 : ℕ).testBit t then 389 else 421
  | 102 => if (0xa000000000000000000000000000 : ℕ).testBit t then 451 else
      if (0x8000000080000000000000000000000 : ℕ).testBit t then 460 else
      if (0xa0a0000000000000 : ℕ).testBit t then 387 else
      if (0x40400000404000000000000000000000 : ℕ).testBit t then 396 else 419
  | 105 => if (0x8000000080000000000000000000000 : ℕ).testBit t then 391 else
      if (0xa000000000000000000000000000 : ℕ).testBit t then 392 else
      if (0x40000000400000000000000000000000 : ℕ).testBit t then 455 else
      if (0xa000000000000000 : ℕ).testBit t then 456 else
      if (0xa0000000a000000000000000000000 : ℕ).testBit t then 359 else 423
  | 106 => if (0x8000000000000000000000000000 : ℕ).testBit t then 327 else
      if (0x8000000000000000 : ℕ).testBit t then 332 else
      if (0x800000008000000000000000000000 : ℕ).testBit t then 199 else
      if (0x8000000080000000000000000000000 : ℕ).testBit t then 231 else
      if (0x40000000400000000000000000000000 : ℕ).testBit t then 236 else
      if (0x20000000200000000000000000000000 : ℕ).testBit t then 263 else 295
  | 107 => if (0xc000000000000000 : ℕ).testBit t then 66 else 14
  | 108 => if (0x20000000200000000000000000000000 : ℕ).testBit t then 167 else 130
  | 109 => if (0x8800000000000000 : ℕ).testBit t then 164 else 135
  | 113 => if (0xa0000000a000000000000000000000 : ℕ).testBit t then 103 else 36
  | 114 => if (0x800000008000000000000000000000 : ℕ).testBit t then 71 else 11
  | 115 => if (0xcc00cc0000000000 : ℕ).testBit t then 98 else 39
  | 117 => if (0x8000800000000000 : ℕ).testBit t then 75 else 7
  | _ => 0

end RankCompetition.NR01.Gale.Small
