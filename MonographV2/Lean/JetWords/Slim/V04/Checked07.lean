import JetWords.Slim.Core
import JetWords.Slim.V04.Checked06

namespace JetWords.Slim.V04.Checked
set_option maxRecDepth 72000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def trial2107 := before m xs sevenCubeOps 2107
private noncomputable def tab2107 : List Packed := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeLive ``JetWords.Slim.V04.m m trial2107 187 [1921,1923,1925,1927,1929,1931,1933,1935,1937,1939,1943,1945,1947,1949,1951,1955,1957,1961,1963,1967,1969,1973,1975,1977,1979,1981,1982,1983,1985,1987,1989,1991,1993,1995,1997,1999,2001,2003,2005,2007,2009,2011,2013,2015,2031,2032,2033,2034,2035,2036,2037,2038,2039,2040,2041,2042,2043,2044,2045,2046,2058,2060,2062,2063,2065,2067,2069,2070,2071,2072,2073,2074,2075,2076,2077,2078,2079,2080,2081,2082,2083,2084,2085,2086,2087,2088,2089,2090,2091,2092,2093,2094,2095,2096,2097,2098,2099,2100,2101,2102,2103,2104,2105,2106])
private noncomputable def ref2107 : State := ⟨2107, tab2107, true⟩

noncomputable def raw1952 := block m xs sevenCubeOps 1920 32 s1920
noncomputable def s1952 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1920 ``raw1952 ``ref2107 1952 32 [1921,1923,1925,1927,1929,1931,1933,1935,1937,1939,1943,1945,1947,1949,1951])

private theorem part1952 : block m xs sevenCubeOps 1920 32 s1920 = s1952 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1952 : before m xs sevenCubeOps 1952 = s1952 :=
  join checked1920 part1952

noncomputable def raw1984 := block m xs sevenCubeOps 1952 32 s1952
noncomputable def s1984 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1952 ``raw1984 ``ref2107 1984 32 [1955,1957,1961,1963,1967,1969,1973,1975,1977,1979,1981,1982,1983])

private theorem part1984 : block m xs sevenCubeOps 1952 32 s1952 = s1984 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1984 : before m xs sevenCubeOps 1984 = s1984 :=
  join checked1952 part1984

noncomputable def raw2016 := block m xs sevenCubeOps 1984 32 s1984
noncomputable def s2016 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1984 ``raw2016 ``ref2107 2016 32 [1985,1987,1989,1991,1993,1995,1997,1999,2001,2003,2005,2007,2009,2011,2013,2015])

private theorem part2016 : block m xs sevenCubeOps 1984 32 s1984 = s2016 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2016 : before m xs sevenCubeOps 2016 = s2016 :=
  join checked1984 part2016

noncomputable def raw2048 := block m xs sevenCubeOps 2016 32 s2016
noncomputable def s2048 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s2016 ``raw2048 ``ref2107 2048 32 [2031,2032,2033,2034,2035,2036,2037,2038,2039,2040,2041,2042,2043,2044,2045,2046])

private theorem part2048 : block m xs sevenCubeOps 2016 32 s2016 = s2048 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2048 : before m xs sevenCubeOps 2048 = s2048 :=
  join checked2016 part2048

noncomputable def raw2080 := block m xs sevenCubeOps 2048 32 s2048
noncomputable def s2080 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s2048 ``raw2080 ``ref2107 2080 32 [2058,2060,2062,2063,2065,2067,2069,2070,2071,2072,2073,2074,2075,2076,2077,2078,2079])

private theorem part2080 : block m xs sevenCubeOps 2048 32 s2048 = s2080 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2080 : before m xs sevenCubeOps 2080 = s2080 :=
  join checked2048 part2080

noncomputable def raw2107 := block m xs sevenCubeOps 2080 27 s2080
noncomputable def s2107 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s2080 ``raw2107 ``ref2107 2107 27 [2080,2081,2082,2083,2084,2085,2086,2087,2088,2089,2090,2091,2092,2093,2094,2095,2096,2097,2098,2099,2100,2101,2102,2103,2104,2105,2106])

private theorem part2107 : block m xs sevenCubeOps 2080 27 s2080 = s2107 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2107 : before m xs sevenCubeOps 2107 = s2107 :=
  join checked2080 part2107

#print axioms checked2107
end JetWords.Slim.V04.Checked
