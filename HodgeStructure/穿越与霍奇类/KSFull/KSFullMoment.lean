import KSFullX3

namespace KSFull
open NineTable Finset

theorem momentY (i j k l : R) : pureMoment YRows i j k l = 352 * W4 i j k l := by
  fin_cases i
  · exact blockY0 j k l
  · exact blockY1 j k l
  · exact blockY2 j k l
  · exact blockY3 j k l

theorem momentX (i j k l : R) : pureMoment XRows i j k l = 1408 * W4 i j k l := by
  fin_cases i
  · exact blockX0 j k l
  · exact blockX1 j k l
  · exact blockX2 j k l
  · exact blockX3 j k l

theorem crossQ (p q : I) : quad p q = cross p q := by
  obtain ⟨i,j⟩ := p
  fin_cases i
  · exact block0 j q.1 q.2
  · exact blockM1 j q.1 q.2
  · exact blockM2 j q.1 q.2
  · exact blockM3 j q.1 q.2

theorem meanZero (p : I) : linear p = 0 := mean0 p.1 p.2

end KSFull
