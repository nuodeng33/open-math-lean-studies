import PrefixSplit
import PrefixScreens.M10L88H5.Part003
import PrefixScreens.M10L88H5.Part004

namespace MF25.PrefixFreedom.Screen.M10L88H5

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node00844 : run 10 88 5 4 ⟨[30,20,10,5,3,2,1,0],1074791471,8,⟨20,30,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00845 : run 10 88 5 4 ⟨[25,20,10,5,3,2,1,0],34604079,9,⟨20,25,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00846 : run 10 88 5 4 ⟨[23,20,10,5,3,2,1,0],9438255,10,⟨20,23,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00847 : run 10 88 5 4 ⟨[22,20,10,5,3,2,1,0],5243951,11,⟨20,22,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00848 : run 10 88 5 4 ⟨[21,20,10,5,3,2,1,0],3146799,12,⟨20,21,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00849 : run 10 88 5 4 ⟨[20,15,10,5,3,2,1,0],1082415,9,⟨10,15,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00850 : run 10 88 5 4 ⟨[20,14,10,5,3,2,1,0],1066031,10,⟨10,14,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00851 : run 10 88 5 4 ⟨[20,13,10,5,3,2,1,0],1057839,10,⟨10,13,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00852 : run 10 88 5 4 ⟨[20,12,10,5,3,2,1,0],1053743,11,⟨10,12,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00853 : run 10 88 5 4 ⟨[20,11,10,5,3,2,1,0],1051695,12,⟨10,11,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00854 : run 10 88 5 4 ⟨[20,10,9,5,3,2,1,0],1050159,13,⟨10,9,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00855 : run 10 88 5 4 ⟨[20,15,10,5,3,2,1,0],1082415,10,⟨10,15,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00856 : run 10 88 5 4 ⟨[20,13,10,5,3,2,1,0],1057839,11,⟨10,13,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00857 : run 10 88 5 4 ⟨[20,12,10,5,3,2,1,0],1053743,12,⟨10,12,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00858 : run 10 88 5 4 ⟨[20,11,10,5,3,2,1,0],1051695,13,⟨10,11,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00859 : run 10 88 5 4 ⟨[20,10,9,5,3,2,1,0],1050159,13,⟨5,9,7⟩,⟨10,20,7⟩⟩ = true := by decide +kernel

theorem node00860 : run 10 88 5 5 ⟨[20,10,5,3,2,1,0],1049647,7,⟨10,20,7⟩,⟨5,10,5⟩⟩ = true := by
  exact splitAt (n:=4)
    [⟨[40,20,10,5,3,2,1,0],1099512677423,7,⟨20,40,7⟩,⟨10,20,7⟩⟩,
      ⟨[30,20,10,5,3,2,1,0],1074791471,8,⟨20,30,7⟩,⟨10,20,7⟩⟩,
      ⟨[25,20,10,5,3,2,1,0],34604079,9,⟨20,25,7⟩,⟨10,20,7⟩⟩,
      ⟨[23,20,10,5,3,2,1,0],9438255,10,⟨20,23,7⟩,⟨10,20,7⟩⟩,
      ⟨[22,20,10,5,3,2,1,0],5243951,11,⟨20,22,7⟩,⟨10,20,7⟩⟩,
      ⟨[21,20,10,5,3,2,1,0],3146799,12,⟨20,21,7⟩,⟨10,20,7⟩⟩,
      ⟨[20,15,10,5,3,2,1,0],1082415,9,⟨10,15,7⟩,⟨10,20,7⟩⟩,
      ⟨[20,14,10,5,3,2,1,0],1066031,10,⟨10,14,7⟩,⟨10,20,7⟩⟩,
      ⟨[20,13,10,5,3,2,1,0],1057839,10,⟨10,13,7⟩,⟨10,20,7⟩⟩,
      ⟨[20,12,10,5,3,2,1,0],1053743,11,⟨10,12,7⟩,⟨10,20,7⟩⟩,
      ⟨[20,11,10,5,3,2,1,0],1051695,12,⟨10,11,7⟩,⟨10,20,7⟩⟩,
      ⟨[20,10,9,5,3,2,1,0],1050159,13,⟨10,9,7⟩,⟨10,20,7⟩⟩,
      ⟨[20,15,10,5,3,2,1,0],1082415,10,⟨10,15,7⟩,⟨10,20,7⟩⟩,
      ⟨[20,13,10,5,3,2,1,0],1057839,11,⟨10,13,7⟩,⟨10,20,7⟩⟩,
      ⟨[20,12,10,5,3,2,1,0],1053743,12,⟨10,12,7⟩,⟨10,20,7⟩⟩,
      ⟨[20,11,10,5,3,2,1,0],1051695,13,⟨10,11,7⟩,⟨10,20,7⟩⟩,
      ⟨[20,10,9,5,3,2,1,0],1050159,13,⟨5,9,7⟩,⟨10,20,7⟩⟩]
    (by decide) (by decide +kernel) (doneCons node00843 (doneCons node00844 (doneCons node00845 (doneCons node00846 (doneCons node00847 (doneCons node00848 (doneCons node00849 (doneCons node00850 (doneCons node00851 (doneCons node00852 (doneCons node00853 (doneCons node00854 (doneCons node00855 (doneCons node00856 (doneCons node00857 (doneCons node00858 (doneCons node00859 doneNil)))))))))))))))))

theorem node00861 : run 10 88 5 5 ⟨[15,10,5,3,2,1,0],33839,8,⟨10,15,7⟩,⟨5,10,5⟩⟩ = true := by decide +kernel

theorem node00862 : run 10 88 5 5 ⟨[13,10,5,3,2,1,0],9263,9,⟨10,13,7⟩,⟨5,10,5⟩⟩ = true := by decide +kernel

theorem node00863 : run 10 88 5 5 ⟨[12,10,5,3,2,1,0],5167,10,⟨10,12,7⟩,⟨5,10,5⟩⟩ = true := by decide +kernel

theorem node00864 : run 10 88 5 5 ⟨[11,10,5,3,2,1,0],3119,11,⟨10,11,7⟩,⟨5,10,5⟩⟩ = true := by decide +kernel

theorem node00865 : run 10 88 5 5 ⟨[10,8,5,3,2,1,0],1327,12,⟨5,8,7⟩,⟨5,10,5⟩⟩ = true := by decide +kernel

theorem node00866 : run 10 88 5 5 ⟨[10,7,5,3,2,1,0],1199,13,⟨5,7,7⟩,⟨5,10,5⟩⟩ = true := by decide +kernel

theorem node00867 : run 10 88 5 6 ⟨[10,5,3,2,1,0],1071,7,⟨5,10,5⟩,⟨3,5,2⟩⟩ = true := by
  exact splitAt (n:=5)
    [⟨[20,10,5,3,2,1,0],1049647,7,⟨10,20,7⟩,⟨5,10,5⟩⟩,
      ⟨[15,10,5,3,2,1,0],33839,8,⟨10,15,7⟩,⟨5,10,5⟩⟩,
      ⟨[13,10,5,3,2,1,0],9263,9,⟨10,13,7⟩,⟨5,10,5⟩⟩,
      ⟨[12,10,5,3,2,1,0],5167,10,⟨10,12,7⟩,⟨5,10,5⟩⟩,
      ⟨[11,10,5,3,2,1,0],3119,11,⟨10,11,7⟩,⟨5,10,5⟩⟩,
      ⟨[10,8,5,3,2,1,0],1327,12,⟨5,8,7⟩,⟨5,10,5⟩⟩,
      ⟨[10,7,5,3,2,1,0],1199,13,⟨5,7,7⟩,⟨5,10,5⟩⟩]
    (by decide) (by decide +kernel) (doneCons node00860 (doneCons node00861 (doneCons node00862 (doneCons node00863 (doneCons node00864 (doneCons node00865 (doneCons node00866 doneNil)))))))

theorem node00868 : run 10 88 5 6 ⟨[8,5,3,2,1,0],303,8,⟨5,8,5⟩,⟨3,5,2⟩⟩ = true := by decide +kernel

theorem node00869 : run 10 88 5 6 ⟨[7,5,3,2,1,0],175,9,⟨5,7,5⟩,⟨3,5,2⟩⟩ = true := by decide +kernel

theorem node00870 : run 10 88 5 6 ⟨[6,5,3,2,1,0],111,10,⟨5,6,5⟩,⟨3,5,2⟩⟩ = true := by decide +kernel

theorem node00871 : run 10 88 5 6 ⟨[6,5,3,2,1,0],111,10,⟨3,6,5⟩,⟨3,5,2⟩⟩ = true := by decide +kernel

theorem node00872 : run 10 88 5 6 ⟨[5,4,3,2,1,0],63,11,⟨3,4,5⟩,⟨3,5,2⟩⟩ = true := by decide +kernel

theorem node00873 : run 10 88 5 6 ⟨[5,4,3,2,1,0],63,11,⟨2,4,5⟩,⟨3,5,2⟩⟩ = true := by decide +kernel

theorem node00874 : run 10 88 5 7 ⟨[5,3,2,1,0],47,5,⟨3,5,2⟩,⟨2,3,0⟩⟩ = true := by
  exact splitAt (n:=6)
    [⟨[10,5,3,2,1,0],1071,7,⟨5,10,5⟩,⟨3,5,2⟩⟩,
      ⟨[8,5,3,2,1,0],303,8,⟨5,8,5⟩,⟨3,5,2⟩⟩,
      ⟨[7,5,3,2,1,0],175,9,⟨5,7,5⟩,⟨3,5,2⟩⟩,
      ⟨[6,5,3,2,1,0],111,10,⟨5,6,5⟩,⟨3,5,2⟩⟩,
      ⟨[6,5,3,2,1,0],111,10,⟨3,6,5⟩,⟨3,5,2⟩⟩,
      ⟨[5,4,3,2,1,0],63,11,⟨3,4,5⟩,⟨3,5,2⟩⟩,
      ⟨[5,4,3,2,1,0],63,11,⟨2,4,5⟩,⟨3,5,2⟩⟩]
    (by decide) (by decide +kernel) (doneCons node00867 (doneCons node00868 (doneCons node00869 (doneCons node00870 (doneCons node00871 (doneCons node00872 (doneCons node00873 doneNil)))))))

theorem node00875 : run 10 88 5 7 ⟨[4,3,2,1,0],31,6,⟨3,4,2⟩,⟨2,3,0⟩⟩ = true := by decide +kernel

theorem node00876 : run 10 88 5 7 ⟨[4,3,2,1,0],31,6,⟨2,4,2⟩,⟨2,3,0⟩⟩ = true := by decide +kernel

theorem node00877 : run 10 88 5 8 ⟨[3,2,1,0],15,2,⟨2,3,0⟩,⟨1,2,0⟩⟩ = true := by
  exact splitAt (n:=7)
    [⟨[6,3,2,1,0],79,4,⟨3,6,2⟩,⟨2,3,0⟩⟩,
      ⟨[5,3,2,1,0],47,5,⟨3,5,2⟩,⟨2,3,0⟩⟩,
      ⟨[4,3,2,1,0],31,6,⟨3,4,2⟩,⟨2,3,0⟩⟩,
      ⟨[4,3,2,1,0],31,6,⟨2,4,2⟩,⟨2,3,0⟩⟩]
    (by decide) (by decide +kernel) (doneCons node00811 (doneCons node00874 (doneCons node00875 (doneCons node00876 doneNil))))

theorem node00878 : run 10 88 5 9 ⟨[2,1,0],7,0,⟨1,2,0⟩,⟨0,0,0⟩⟩ = true := by
  exact splitAt (n:=8)
    [⟨[4,2,1,0],23,1,⟨2,4,0⟩,⟨1,2,0⟩⟩,
      ⟨[3,2,1,0],15,2,⟨2,3,0⟩,⟨1,2,0⟩⟩]
    (by decide) (by decide +kernel) (doneCons node00688 (doneCons node00877 doneNil))

theorem node00879 : run 10 88 5 10 ⟨[1,0],3,0,⟨0,0,0⟩,⟨0,0,0⟩⟩ = true := by
  exact splitAt (n:=9)
    [⟨[2,1,0],7,0,⟨1,2,0⟩,⟨0,0,0⟩⟩]
    (by decide) (by decide +kernel) (doneCons node00878 doneNil)

theorem checked : excludes 10 88 5 = true := node00879

end MF25.PrefixFreedom.Screen.M10L88H5
