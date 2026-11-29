import MatrixCertificates.MultiplicationChart

namespace MultiplicationBudget.Chart

private abbrev F := ZMod 101
private abbrev M := Matrix (Fin 33) (Fin 33) F
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def a0 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0]
private def a1 : Fin 33 → F := ![33,49,49,29,29,95,95,77,43,43,25,25,100,27,6,6,24,0,0,0,0,0,1,1,4,94,1,1,1,94,25,21,0]
private def a2 : Fin 33 → F := ![29,51,1,51,1,79,57,65,27,54,3,6,60,68,51,1,10,39,78,73,76,73,88,75,43,42,1,2,4,79,40,6,2]
private def a3 : Fin 33 → F := ![39,56,67,59,76,67,100,83,22,66,2,6,7,91,27,81,44,3,9,61,86,99,54,61,88,33,1,3,9,86,99,97,29]
private def a4 : Fin 33 → F := ![62,59,34,21,84,19,76,7,9,36,13,52,42,62,40,59,36,68,70,41,99,95,56,22,10,34,1,4,16,89,65,75,58]
private def a5 : Fin 33 → F := ![19,3,15,76,77,77,82,48,56,78,16,80,69,11,8,40,85,46,28,9,19,35,74,67,54,13,1,5,25,35,6,28,25]
private def a6 : Fin 33 → F := ![28,1,6,42,50,77,58,1,63,75,71,22,77,7,59,51,27,97,77,17,75,72,16,96,33,3,1,6,36,39,94,90,52]
private def a7 : Fin 33 → F := ![89,33,29,71,93,26,81,14,64,44,95,59,90,28,43,99,62,66,58,20,96,39,44,5,47,64,1,7,49,1,73,71,68]
private def a8 : Fin 33 → F := ![45,42,33,35,78,38,1,88,79,26,2,16,95,36,24,91,29,61,84,19,88,10,97,69,12,29,1,8,64,43,99,26,91]
private def a9 : Fin 33 → F := ![34,66,89,61,44,19,70,86,43,84,73,51,54,34,38,39,71,7,63,37,42,42,21,88,10,25,1,9,81,54,54,16,90]
private def a10 : Fin 33 → F := ![78,39,87,68,74,85,42,6,26,58,33,27,76,1,29,88,27,35,47,50,99,11,97,61,52,6,1,10,100,86,32,35,46]
private def a11 : Fin 33 → F := ![39,88,59,75,17,65,8,20,86,37,45,91,76,85,13,42,4,47,12,30,100,80,56,10,25,16,1,11,20,32,66,23,19]
private def a12 : Fin 33 → F := ![1,2,24,11,31,13,55,2,53,30,51,6,70,87,84,99,44,71,44,42,32,78,5,60,94,62,1,12,43,68,90,89,21]
private def a13 : Fin 33 → F := ![77,97,49,26,35,72,27,61,30,87,71,14,84,3,24,9,54,68,76,52,74,74,37,77,58,67,1,13,68,29,29,58,54]
private def a14 : Fin 33 → F := ![86,56,77,69,57,66,15,35,13,81,54,49,47,38,74,26,27,18,50,83,80,43,78,82,23,10,1,14,95,51,11,57,27]
private def a15 : Fin 33 → F := ![81,27,1,67,96,42,24,16,18,68,85,63,42,44,13,94,29,96,26,51,39,99,36,35,57,2,1,15,23,85,6,56,84]
private def a16 : Fin 33 → F := ![32,40,34,78,36,75,89,89,65,30,8,27,27,76,65,30,30,6,96,96,57,15,5,80,80,98,1,16,54,51,40,15,9]
private def a17 : Fin 33 → F := ![87,32,39,24,4,66,11,3,77,97,28,72,38,1,83,98,91,91,32,73,79,22,67,28,26,6,1,17,87,98,3,5,25]
private def a18 : Fin 33 → F := ![14,75,37,87,51,27,82,90,68,12,57,16,89,50,21,75,70,44,85,12,51,99,32,71,73,83,1,18,21,53,91,41,30]
private def a19 : Fin 33 → F := ![80,99,63,10,89,15,83,51,2,38,51,60,32,29,6,13,81,17,20,78,77,96,70,17,36,20,1,19,58,92,36,67,5]
private def a20 : Fin 33 → F := ![6,27,35,37,33,49,71,37,58,49,34,74,3,100,93,42,29,75,86,69,78,35,32,34,86,5,1,20,97,41,43,13,77]
private def a21 : Fin 33 → F := ![98,2,42,52,82,14,92,9,34,7,31,45,56,40,95,76,25,35,28,73,81,13,98,38,63,45,1,21,37,89,28,22,25]
private def a22 : Fin 33 → F := ![68,81,65,40,72,94,48,39,83,8,72,69,75,77,2,44,61,19,14,24,61,77,79,21,36,41,1,22,80,60,36,71,31]
private def a23 : Fin 33 → F := ![98,57,99,62,12,12,74,14,46,48,86,59,33,83,92,96,40,11,51,97,94,10,44,2,85,73,1,23,24,68,76,62,54]
private def a24 : Fin 33 → F := ![68,34,8,48,41,28,66,45,67,93,77,30,48,54,96,82,10,53,60,96,7,90,21,100,59,79,1,24,71,47,56,25,7]
private def a25 : Fin 33 → F := ![86,36,92,18,46,22,45,89,56,87,14,47,75,35,21,20,62,13,22,48,83,16,79,56,12,46,1,25,19,12,23,49,23]
private def a26 : Fin 33 → F := ![28,24,18,36,27,38,79,77,67,25,9,32,90,89,72,54,13,43,7,26,10,69,60,45,95,21,1,26,70,100,84,72,69]
private def a27 : Fin 33 → F := ![44,28,49,95,40,89,80,59,58,51,71,99,97,49,69,45,90,49,10,20,58,9,98,20,40,15,1,27,22,67,40,53,91]
private def a28 : Fin 33 → F := ![28,49,59,99,45,53,70,59,34,43,98,17,10,55,2,56,27,68,86,9,100,60,7,95,44,40,1,28,77,59,96,47,12]
private def a29 : Fin 33 → F := ![50,20,75,47,50,85,41,72,80,98,84,12,26,74,19,46,66,50,36,78,20,95,78,40,53,11,1,29,33,52,45,25,69]
private def a30 : Fin 33 → F := ![77,93,63,11,27,31,21,85,47,97,5,49,30,88,27,2,61,43,78,56,70,76,92,33,47,84,1,30,92,23,100,91,30]
private def a31 : Fin 33 → F := ![29,51,66,8,46,20,14,10,87,71,25,68,63,70,47,43,74,97,78,99,9,17,24,37,12,47,1,31,52,6,45,85,54]
private def a32 : Fin 33 → F := ![86,51,16,99,37,32,14,25,62,65,93,47,19,97,68,55,91,86,25,23,43,71,23,29,59,62,1,32,14,16,64,83,12]
private def a : M := ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32]

private def b0 : Fin 33 → F := ![39,98,40,69,89,60,25,9,72,46,74,58,43,100,55,37,28,41,82,17,88,98,50,45,58,10,67,43,91,42,60,78,6]
private def b1 : Fin 33 → F := ![69,35,18,47,67,16,73,32,94,97,19,74,97,31,27,64,81,42,54,83,28,82,7,6,38,100,44,13,93,3,42,90,51]
private def b2 : Fin 33 → F := ![94,71,78,88,0,100,31,77,4,78,79,91,72,29,37,99,51,41,57,60,10,75,39,53,46,59,34,5,74,19,64,92,11]
private def b3 : Fin 33 → F := ![58,20,46,98,3,51,6,82,31,94,10,8,63,10,68,48,45,73,35,53,32,66,54,14,76,40,10,77,83,100,81,93,89]
private def b4 : Fin 33 → F := ![53,56,92,50,25,27,73,17,76,43,29,97,61,8,30,76,34,98,13,15,78,69,37,20,78,40,54,60,1,89,6,30,81]
private def b5 : Fin 33 → F := ![31,70,49,53,70,52,52,49,96,63,75,46,36,84,41,30,72,30,41,64,36,31,53,37,44,50,85,26,32,97,18,99,5]
private def b6 : Fin 33 → F := ![36,24,30,77,1,65,9,55,87,99,4,59,59,100,29,66,2,83,95,49,41,18,46,39,50,8,90,6,6,19,88,82,94]
private def b7 : Fin 33 → F := ![49,31,16,24,31,31,77,68,36,21,69,74,2,4,43,3,91,8,15,78,57,13,89,49,99,73,92,5,52,25,14,94,82]
private def b8 : Fin 33 → F := ![62,10,27,90,21,68,96,24,94,35,80,72,44,53,70,89,69,43,85,22,41,65,52,72,86,80,94,92,51,2,80,33,17]
private def b9 : Fin 33 → F := ![95,46,49,46,77,45,17,48,60,46,45,47,40,90,33,33,32,97,96,78,18,11,33,65,60,43,45,45,7,74,47,54,95]
private def b10 : Fin 33 → F := ![57,7,37,59,1,59,95,88,32,16,29,0,4,85,69,62,49,93,94,14,82,21,3,80,36,39,52,79,45,99,65,7,58]
private def b11 : Fin 33 → F := ![30,53,39,75,73,73,10,91,5,85,38,14,71,27,38,13,16,57,8,7,79,95,89,53,64,63,40,94,76,26,73,46,96]
private def b12 : Fin 33 → F := ![17,46,34,55,63,5,60,40,33,72,78,2,22,25,3,46,93,93,36,64,33,58,67,45,75,7,84,51,78,91,70,71,100]
private def b13 : Fin 33 → F := ![57,48,80,11,70,49,15,52,1,68,83,56,35,56,100,65,26,0,39,31,78,79,89,96,16,32,24,4,76,6,76,83,15]
private def b14 : Fin 33 → F := ![96,92,3,16,2,70,91,22,51,84,1,79,63,62,38,26,96,51,6,63,67,59,53,90,58,7,81,14,40,5,23,40,67]
private def b15 : Fin 33 → F := ![100,18,37,88,32,61,23,10,1,79,52,72,75,95,0,79,72,1,84,12,25,25,84,50,84,58,30,21,31,51,95,9,62]
private def b16 : Fin 33 → F := ![86,62,86,79,22,78,50,47,8,8,100,88,68,21,4,48,10,17,10,47,33,21,80,30,84,30,3,29,43,46,65,99,13]
private def b17 : Fin 33 → F := ![25,54,98,80,27,3,10,66,95,91,39,33,11,33,51,25,29,26,100,30,1,37,31,28,11,37,39,21,24,46,66,59,88]
private def b18 : Fin 33 → F := ![23,51,73,10,94,35,7,27,41,35,76,41,33,72,71,10,66,22,96,39,58,84,15,3,46,24,5,9,54,41,61,95,98]
private def b19 : Fin 33 → F := ![77,13,10,84,97,96,39,77,58,95,65,71,27,28,50,96,65,50,63,34,69,60,57,45,95,77,21,26,69,8,66,97,34]
private def b20 : Fin 33 → F := ![3,19,15,65,89,67,12,10,30,51,52,85,91,60,86,84,97,59,70,17,18,3,23,34,2,23,52,63,30,86,93,10,16]
private def b21 : Fin 33 → F := ![31,19,26,67,22,67,88,51,27,17,61,47,82,21,12,74,19,33,94,6,42,38,81,87,91,94,81,40,18,80,26,24,50]
private def b22 : Fin 33 → F := ![71,93,66,66,26,52,90,35,86,35,52,66,93,54,16,28,67,90,9,55,60,23,78,12,11,62,59,95,31,63,52,64,58]
private def b23 : Fin 33 → F := ![32,10,70,33,2,23,29,12,37,0,25,40,97,66,21,82,40,33,16,44,96,49,19,29,13,7,4,93,13,91,62,54,71]
private def b24 : Fin 33 → F := ![10,76,85,42,94,43,88,40,100,0,26,87,81,85,36,16,13,35,18,34,23,93,94,87,94,52,75,18,8,1,70,26,67]
private def b25 : Fin 33 → F := ![69,95,74,64,75,46,5,50,29,56,88,95,11,98,59,68,43,75,73,89,98,45,20,88,15,26,46,12,38,82,10,39,37]
private def b26 : Fin 33 → F := ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def b27 : Fin 33 → F := ![25,32,55,71,100,57,64,91,81,10,50,56,28,20,49,34,19,30,83,19,37,63,87,61,27,78,7,33,72,77,71,89,41]
private def b28 : Fin 33 → F := ![50,67,68,69,34,70,4,99,89,73,12,59,84,57,7,18,51,97,96,14,47,90,74,84,44,37,99,72,92,89,5,96,73]
private def b29 : Fin 33 → F := ![9,2,4,59,11,96,31,30,51,48,98,64,96,58,28,18,75,93,100,28,88,31,68,68,18,94,35,84,8,92,60,45,27]
private def b30 : Fin 33 → F := ![50,14,48,8,69,80,91,93,65,67,14,49,84,64,32,64,75,44,5,94,72,34,69,85,9,84,78,20,39,37,92,77,12]
private def b31 : Fin 33 → F := ![59,51,100,24,68,54,10,44,22,59,58,72,10,43,42,7,53,76,68,67,16,50,95,56,18,72,72,98,35,51,42,56,69]
private def b32 : Fin 33 → F := ![85,7,43,75,37,15,84,92,66,26,21,59,23,19,68,80,16,80,68,19,23,59,21,26,66,92,84,15,37,75,43,7,85]
private def b : M := ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32]

private theorem ar0 : sampleJac F 0 = a0 := by funext j; fin_cases j <;> rfl
private theorem br0 : (a * b) 0 = (1 : M) 0 := by funext j; fin_cases j <;> rfl
private theorem ar1 : sampleJac F 1 = a1 := by funext j; fin_cases j <;> rfl
private theorem br1 : (a * b) 1 = (1 : M) 1 := by funext j; fin_cases j <;> rfl
private theorem ar2 : sampleJac F 2 = a2 := by funext j; fin_cases j <;> rfl
private theorem br2 : (a * b) 2 = (1 : M) 2 := by funext j; fin_cases j <;> rfl
private theorem ar3 : sampleJac F 3 = a3 := by funext j; fin_cases j <;> rfl
private theorem br3 : (a * b) 3 = (1 : M) 3 := by funext j; fin_cases j <;> rfl
private theorem ar4 : sampleJac F 4 = a4 := by funext j; fin_cases j <;> rfl
private theorem br4 : (a * b) 4 = (1 : M) 4 := by funext j; fin_cases j <;> rfl
private theorem ar5 : sampleJac F 5 = a5 := by funext j; fin_cases j <;> rfl
private theorem br5 : (a * b) 5 = (1 : M) 5 := by funext j; fin_cases j <;> rfl
private theorem ar6 : sampleJac F 6 = a6 := by funext j; fin_cases j <;> rfl
private theorem br6 : (a * b) 6 = (1 : M) 6 := by funext j; fin_cases j <;> rfl
private theorem ar7 : sampleJac F 7 = a7 := by funext j; fin_cases j <;> rfl
private theorem br7 : (a * b) 7 = (1 : M) 7 := by funext j; fin_cases j <;> rfl
private theorem ar8 : sampleJac F 8 = a8 := by funext j; fin_cases j <;> rfl
private theorem br8 : (a * b) 8 = (1 : M) 8 := by funext j; fin_cases j <;> rfl
private theorem ar9 : sampleJac F 9 = a9 := by funext j; fin_cases j <;> rfl
private theorem br9 : (a * b) 9 = (1 : M) 9 := by funext j; fin_cases j <;> rfl
private theorem ar10 : sampleJac F 10 = a10 := by funext j; fin_cases j <;> rfl
private theorem br10 : (a * b) 10 = (1 : M) 10 := by funext j; fin_cases j <;> rfl
private theorem ar11 : sampleJac F 11 = a11 := by funext j; fin_cases j <;> rfl
private theorem br11 : (a * b) 11 = (1 : M) 11 := by funext j; fin_cases j <;> rfl
private theorem ar12 : sampleJac F 12 = a12 := by funext j; fin_cases j <;> rfl
private theorem br12 : (a * b) 12 = (1 : M) 12 := by funext j; fin_cases j <;> rfl
private theorem ar13 : sampleJac F 13 = a13 := by funext j; fin_cases j <;> rfl
private theorem br13 : (a * b) 13 = (1 : M) 13 := by funext j; fin_cases j <;> rfl
private theorem ar14 : sampleJac F 14 = a14 := by funext j; fin_cases j <;> rfl
private theorem br14 : (a * b) 14 = (1 : M) 14 := by funext j; fin_cases j <;> rfl
private theorem ar15 : sampleJac F 15 = a15 := by funext j; fin_cases j <;> rfl
private theorem br15 : (a * b) 15 = (1 : M) 15 := by funext j; fin_cases j <;> rfl
private theorem ar16 : sampleJac F 16 = a16 := by funext j; fin_cases j <;> rfl
private theorem br16 : (a * b) 16 = (1 : M) 16 := by funext j; fin_cases j <;> rfl
private theorem ar17 : sampleJac F 17 = a17 := by funext j; fin_cases j <;> rfl
private theorem br17 : (a * b) 17 = (1 : M) 17 := by funext j; fin_cases j <;> rfl
private theorem ar18 : sampleJac F 18 = a18 := by funext j; fin_cases j <;> rfl
private theorem br18 : (a * b) 18 = (1 : M) 18 := by funext j; fin_cases j <;> rfl
private theorem ar19 : sampleJac F 19 = a19 := by funext j; fin_cases j <;> rfl
private theorem br19 : (a * b) 19 = (1 : M) 19 := by funext j; fin_cases j <;> rfl
private theorem ar20 : sampleJac F 20 = a20 := by funext j; fin_cases j <;> rfl
private theorem br20 : (a * b) 20 = (1 : M) 20 := by funext j; fin_cases j <;> rfl
private theorem ar21 : sampleJac F 21 = a21 := by funext j; fin_cases j <;> rfl
private theorem br21 : (a * b) 21 = (1 : M) 21 := by funext j; fin_cases j <;> rfl
private theorem ar22 : sampleJac F 22 = a22 := by funext j; fin_cases j <;> rfl
private theorem br22 : (a * b) 22 = (1 : M) 22 := by funext j; fin_cases j <;> rfl
private theorem ar23 : sampleJac F 23 = a23 := by funext j; fin_cases j <;> rfl
private theorem br23 : (a * b) 23 = (1 : M) 23 := by funext j; fin_cases j <;> rfl
private theorem ar24 : sampleJac F 24 = a24 := by funext j; fin_cases j <;> rfl
private theorem br24 : (a * b) 24 = (1 : M) 24 := by funext j; fin_cases j <;> rfl
private theorem ar25 : sampleJac F 25 = a25 := by funext j; fin_cases j <;> rfl
private theorem br25 : (a * b) 25 = (1 : M) 25 := by funext j; fin_cases j <;> rfl
private theorem ar26 : sampleJac F 26 = a26 := by funext j; fin_cases j <;> rfl
private theorem br26 : (a * b) 26 = (1 : M) 26 := by funext j; fin_cases j <;> rfl
private theorem ar27 : sampleJac F 27 = a27 := by funext j; fin_cases j <;> rfl
private theorem br27 : (a * b) 27 = (1 : M) 27 := by funext j; fin_cases j <;> rfl
private theorem ar28 : sampleJac F 28 = a28 := by funext j; fin_cases j <;> rfl
private theorem br28 : (a * b) 28 = (1 : M) 28 := by funext j; fin_cases j <;> rfl
private theorem ar29 : sampleJac F 29 = a29 := by funext j; fin_cases j <;> rfl
private theorem br29 : (a * b) 29 = (1 : M) 29 := by funext j; fin_cases j <;> rfl
private theorem ar30 : sampleJac F 30 = a30 := by funext j; fin_cases j <;> rfl
private theorem br30 : (a * b) 30 = (1 : M) 30 := by funext j; fin_cases j <;> rfl
private theorem ar31 : sampleJac F 31 = a31 := by funext j; fin_cases j <;> rfl
private theorem br31 : (a * b) 31 = (1 : M) 31 := by funext j; fin_cases j <;> rfl
private theorem ar32 : sampleJac F 32 = a32 := by funext j; fin_cases j <;> rfl
private theorem br32 : (a * b) 32 = (1 : M) 32 := by funext j; fin_cases j <;> rfl
private theorem amodel : sampleJac F = a := by
  funext i; fin_cases i
  · exact ar0
  · exact ar1
  · exact ar2
  · exact ar3
  · exact ar4
  · exact ar5
  · exact ar6
  · exact ar7
  · exact ar8
  · exact ar9
  · exact ar10
  · exact ar11
  · exact ar12
  · exact ar13
  · exact ar14
  · exact ar15
  · exact ar16
  · exact ar17
  · exact ar18
  · exact ar19
  · exact ar20
  · exact ar21
  · exact ar22
  · exact ar23
  · exact ar24
  · exact ar25
  · exact ar26
  · exact ar27
  · exact ar28
  · exact ar29
  · exact ar30
  · exact ar31
  · exact ar32
private theorem ab : a * b = 1 := by
  funext i; fin_cases i
  · exact br0
  · exact br1
  · exact br2
  · exact br3
  · exact br4
  · exact br5
  · exact br6
  · exact br7
  · exact br8
  · exact br9
  · exact br10
  · exact br11
  · exact br12
  · exact br13
  · exact br14
  · exact br15
  · exact br16
  · exact br17
  · exact br18
  · exact br19
  · exact br20
  · exact br21
  · exact br22
  · exact br23
  · exact br24
  · exact br25
  · exact br26
  · exact br27
  · exact br28
  · exact br29
  · exact br30
  · exact br31
  · exact br32
theorem jac_modular_unit : IsUnit (sampleJac (ZMod 101)).det := by
  rw [amodel]
  apply isUnit_of_mul_eq_one _ b.det
  rw [← Matrix.det_mul, ab, Matrix.det_one]

end MultiplicationBudget.Chart
#print axioms MultiplicationBudget.Chart.jac_modular_unit
