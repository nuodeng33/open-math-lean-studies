import SevenNormThenRingPilot

-- SevenDirectConeBMergedPart00.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeBRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[0]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (0:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (0:ℕ) := by
  change v 925 = _
  have h925 := hg 925 (.add 656 924) (by decide +kernel)
  have h924 := hg 924 (.mul 75 816) (by decide +kernel)
  have h816 := hg 816 (.mul 74 814) (by decide +kernel)
  have h814 := hg 814 (.mul 16 20) (by decide +kernel)
  have h656 := hg 656 (.mul 74 654) (by decide +kernel)
  have h654 := hg 654 (.mul 9 12) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h925 h924 h816 h814 h656 h654 h75
  simp only [h925,h924,h816,h814,h656,h654,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[1]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (1:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (1:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitB,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeBRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[2]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (2:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (2:ℕ) := by
  change v 927 = _
  have h927 := hg 927 (.add 683 926) (by decide +kernel)
  have h926 := hg 926 (.mul 75 845) (by decide +kernel)
  have h845 := hg 845 (.add 821 844) (by decide +kernel)
  have h844 := hg 844 (.mul 74 841) (by decide +kernel)
  have h841 := hg 841 (.mul 20 108) (by decide +kernel)
  have h821 := hg 821 (.add 815 820) (by decide +kernel)
  have h820 := hg 820 (.mul 74 818) (by decide +kernel)
  have h818 := hg 818 (.mul 16 111) (by decide +kernel)
  have h815 := hg 815 (.mul 73 814) (by decide +kernel)
  have h814 := hg 814 (.mul 16 20) (by decide +kernel)
  have h683 := hg 683 (.add 661 682) (by decide +kernel)
  have h682 := hg 682 (.mul 74 679) (by decide +kernel)
  have h679 := hg 679 (.mul 12 105) (by decide +kernel)
  have h661 := hg 661 (.add 655 660) (by decide +kernel)
  have h660 := hg 660 (.mul 74 658) (by decide +kernel)
  have h658 := hg 658 (.mul 9 89) (by decide +kernel)
  have h655 := hg 655 (.mul 73 654) (by decide +kernel)
  have h654 := hg 654 (.mul 9 12) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h927 h926 h845 h844 h841 h821 h820 h818 h815 h814 h683 h682 h679 h661 h660 h658 h655 h654 h75
  simp only [h927,h926,h845,h844,h841,h821,h820,h818,h815,h814,h683,h682,h679,h661,h660,h658,h655,h654,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[3]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (3:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (3:ℕ) := by
  change v 929 = _
  have h929 := hg 929 (.add 669 928) (by decide +kernel)
  have h928 := hg 928 (.mul 75 830) (by decide +kernel)
  have h830 := hg 830 (.add 817 829) (by decide +kernel)
  have h829 := hg 829 (.mul 15 20) (by decide +kernel)
  have h817 := hg 817 (.mul 16 19) (by decide +kernel)
  have h669 := hg 669 (.add 657 668) (by decide +kernel)
  have h668 := hg 668 (.mul 8 12) (by decide +kernel)
  have h657 := hg 657 (.mul 9 11) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h929 h928 h830 h829 h817 h669 h668 h657 h75
  simp only [h929,h928,h830,h829,h817,h669,h668,h657,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[4]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (4:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (4:ℕ) := by
  change v 931 = _
  have h931 := hg 931 (.add 716 930) (by decide +kernel)
  have h930 := hg 930 (.mul 75 880) (by decide +kernel)
  have h880 := hg 880 (.add 852 879) (by decide +kernel)
  have h879 := hg 879 (.mul 74 876) (by decide +kernel)
  have h876 := hg 876 (.mul 20 109) (by decide +kernel)
  have h852 := hg 852 (.add 843 851) (by decide +kernel)
  have h851 := hg 851 (.mul 74 848) (by decide +kernel)
  have h848 := hg 848 (.mul 108 111) (by decide +kernel)
  have h843 := hg 843 (.add 832 842) (by decide +kernel)
  have h842 := hg 842 (.mul 73 841) (by decide +kernel)
  have h841 := hg 841 (.mul 20 108) (by decide +kernel)
  have h832 := hg 832 (.add 826 831) (by decide +kernel)
  have h831 := hg 831 (.mul 15 19) (by decide +kernel)
  have h826 := hg 826 (.add 819 825) (by decide +kernel)
  have h825 := hg 825 (.mul 74 823) (by decide +kernel)
  have h823 := hg 823 (.mul 16 112) (by decide +kernel)
  have h819 := hg 819 (.mul 73 818) (by decide +kernel)
  have h818 := hg 818 (.mul 16 111) (by decide +kernel)
  have h716 := hg 716 (.add 690 715) (by decide +kernel)
  have h715 := hg 715 (.mul 74 712) (by decide +kernel)
  have h712 := hg 712 (.mul 12 106) (by decide +kernel)
  have h690 := hg 690 (.add 681 689) (by decide +kernel)
  have h689 := hg 689 (.mul 74 686) (by decide +kernel)
  have h686 := hg 686 (.mul 89 105) (by decide +kernel)
  have h681 := hg 681 (.add 671 680) (by decide +kernel)
  have h680 := hg 680 (.mul 73 679) (by decide +kernel)
  have h679 := hg 679 (.mul 12 105) (by decide +kernel)
  have h671 := hg 671 (.add 666 670) (by decide +kernel)
  have h670 := hg 670 (.mul 8 11) (by decide +kernel)
  have h666 := hg 666 (.add 659 665) (by decide +kernel)
  have h665 := hg 665 (.mul 74 663) (by decide +kernel)
  have h663 := hg 663 (.mul 4 9) (by decide +kernel)
  have h659 := hg 659 (.mul 73 658) (by decide +kernel)
  have h658 := hg 658 (.mul 9 89) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h931 h930 h880 h879 h876 h852 h851 h848 h843 h842 h841 h832 h831 h826 h825 h823 h819 h818 h716 h715 h712 h690 h689 h686 h681 h680 h679 h671 h670 h666 h665 h663 h659 h658 h75
  simp only [h931,h930,h880,h879,h876,h852,h851,h848,h843,h842,h841,h832,h831,h826,h825,h823,h819,h818,h716,h715,h712,h690,h689,h686,h681,h680,h679,h671,h670,h666,h665,h663,h659,h658,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[5]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (5:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (5:ℕ) := by
  change v 933 = _
  have h933 := hg 933 (.add 701 932) (by decide +kernel)
  have h932 := hg 932 (.mul 75 864) (by decide +kernel)
  have h864 := hg 864 (.add 847 863) (by decide +kernel)
  have h863 := hg 863 (.mul 14 20) (by decide +kernel)
  have h847 := hg 847 (.add 834 846) (by decide +kernel)
  have h846 := hg 846 (.mul 19 108) (by decide +kernel)
  have h834 := hg 834 (.add 822 833) (by decide +kernel)
  have h833 := hg 833 (.mul 15 111) (by decide +kernel)
  have h822 := hg 822 (.mul 16 18) (by decide +kernel)
  have h701 := hg 701 (.add 685 700) (by decide +kernel)
  have h700 := hg 700 (.mul 7 12) (by decide +kernel)
  have h685 := hg 685 (.add 673 684) (by decide +kernel)
  have h684 := hg 684 (.mul 11 105) (by decide +kernel)
  have h673 := hg 673 (.add 662 672) (by decide +kernel)
  have h672 := hg 672 (.mul 8 89) (by decide +kernel)
  have h662 := hg 662 (.mul 9 10) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h933 h932 h864 h863 h847 h846 h834 h833 h822 h701 h700 h685 h684 h673 h672 h662 h75
  simp only [h933,h932,h864,h863,h847,h846,h834,h833,h822,h701,h700,h685,h684,h673,h672,h662,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[6]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (6:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (6:ℕ) := by
  change v 935 = _
  have h935 := hg 935 (.add 749 934) (by decide +kernel)
  have h934 := hg 934 (.mul 75 887) (by decide +kernel)
  have h887 := hg 887 (.add 878 886) (by decide +kernel)
  have h886 := hg 886 (.mul 74 883) (by decide +kernel)
  have h883 := hg 883 (.mul 109 111) (by decide +kernel)
  have h878 := hg 878 (.add 866 877) (by decide +kernel)
  have h877 := hg 877 (.mul 73 876) (by decide +kernel)
  have h876 := hg 876 (.mul 20 109) (by decide +kernel)
  have h866 := hg 866 (.add 859 865) (by decide +kernel)
  have h865 := hg 865 (.mul 14 19) (by decide +kernel)
  have h859 := hg 859 (.add 850 858) (by decide +kernel)
  have h858 := hg 858 (.mul 74 855) (by decide +kernel)
  have h855 := hg 855 (.mul 108 112) (by decide +kernel)
  have h850 := hg 850 (.add 836 849) (by decide +kernel)
  have h849 := hg 849 (.mul 73 848) (by decide +kernel)
  have h848 := hg 848 (.mul 108 111) (by decide +kernel)
  have h836 := hg 836 (.add 824 835) (by decide +kernel)
  have h835 := hg 835 (.mul 15 18) (by decide +kernel)
  have h824 := hg 824 (.mul 73 823) (by decide +kernel)
  have h823 := hg 823 (.mul 16 112) (by decide +kernel)
  have h749 := hg 749 (.add 723 748) (by decide +kernel)
  have h748 := hg 748 (.mul 74 745) (by decide +kernel)
  have h745 := hg 745 (.mul 12 93) (by decide +kernel)
  have h723 := hg 723 (.add 714 722) (by decide +kernel)
  have h722 := hg 722 (.mul 74 719) (by decide +kernel)
  have h719 := hg 719 (.mul 89 106) (by decide +kernel)
  have h714 := hg 714 (.add 703 713) (by decide +kernel)
  have h713 := hg 713 (.mul 73 712) (by decide +kernel)
  have h712 := hg 712 (.mul 12 106) (by decide +kernel)
  have h703 := hg 703 (.add 697 702) (by decide +kernel)
  have h702 := hg 702 (.mul 7 11) (by decide +kernel)
  have h697 := hg 697 (.add 688 696) (by decide +kernel)
  have h696 := hg 696 (.mul 74 693) (by decide +kernel)
  have h693 := hg 693 (.mul 4 105) (by decide +kernel)
  have h688 := hg 688 (.add 675 687) (by decide +kernel)
  have h687 := hg 687 (.mul 73 686) (by decide +kernel)
  have h686 := hg 686 (.mul 89 105) (by decide +kernel)
  have h675 := hg 675 (.add 664 674) (by decide +kernel)
  have h674 := hg 674 (.mul 8 10) (by decide +kernel)
  have h664 := hg 664 (.mul 73 663) (by decide +kernel)
  have h663 := hg 663 (.mul 4 9) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h935 h934 h887 h886 h883 h878 h877 h876 h866 h865 h859 h858 h855 h850 h849 h848 h836 h835 h824 h823 h749 h748 h745 h723 h722 h719 h714 h713 h712 h703 h702 h697 h696 h693 h688 h687 h686 h675 h674 h664 h663 h75
  simp only [h935,h934,h887,h886,h883,h878,h877,h876,h866,h865,h859,h858,h855,h850,h849,h848,h836,h835,h824,h823,h749,h748,h745,h723,h722,h719,h714,h713,h712,h703,h702,h697,h696,h693,h688,h687,h686,h675,h674,h664,h663,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[7]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (7:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (7:ℕ) := by
  change v 937 = _
  have h937 := hg 937 (.add 734 936) (by decide +kernel)
  have h936 := hg 936 (.mul 75 899) (by decide +kernel)
  have h899 := hg 899 (.add 882 898) (by decide +kernel)
  have h898 := hg 898 (.mul 20 110) (by decide +kernel)
  have h882 := hg 882 (.add 868 881) (by decide +kernel)
  have h881 := hg 881 (.mul 19 109) (by decide +kernel)
  have h868 := hg 868 (.add 854 867) (by decide +kernel)
  have h867 := hg 867 (.mul 14 111) (by decide +kernel)
  have h854 := hg 854 (.add 838 853) (by decide +kernel)
  have h853 := hg 853 (.mul 18 108) (by decide +kernel)
  have h838 := hg 838 (.add 827 837) (by decide +kernel)
  have h837 := hg 837 (.mul 15 112) (by decide +kernel)
  have h827 := hg 827 (.mul 16 113) (by decide +kernel)
  have h734 := hg 734 (.add 718 733) (by decide +kernel)
  have h733 := hg 733 (.mul 12 107) (by decide +kernel)
  have h718 := hg 718 (.add 705 717) (by decide +kernel)
  have h717 := hg 717 (.mul 11 106) (by decide +kernel)
  have h705 := hg 705 (.add 692 704) (by decide +kernel)
  have h704 := hg 704 (.mul 7 89) (by decide +kernel)
  have h692 := hg 692 (.add 677 691) (by decide +kernel)
  have h691 := hg 691 (.mul 10 105) (by decide +kernel)
  have h677 := hg 677 (.add 667 676) (by decide +kernel)
  have h676 := hg 676 (.mul 4 8) (by decide +kernel)
  have h667 := hg 667 (.mul 0 9) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h937 h936 h899 h898 h882 h881 h868 h867 h854 h853 h838 h837 h827 h734 h733 h718 h717 h705 h704 h692 h691 h677 h676 h667 h75
  simp only [h937,h936,h899,h898,h882,h881,h868,h867,h854,h853,h838,h837,h827,h734,h733,h718,h717,h705,h704,h692,h691,h677,h676,h667,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[8]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (8:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (8:ℕ) := by
  change v 939 = _
  have h939 := hg 939 (.add 779 938) (by decide +kernel)
  have h938 := hg 938 (.mul 75 901) (by decide +kernel)
  have h901 := hg 901 (.add 894 900) (by decide +kernel)
  have h900 := hg 900 (.mul 19 110) (by decide +kernel)
  have h894 := hg 894 (.add 885 893) (by decide +kernel)
  have h893 := hg 893 (.mul 74 890) (by decide +kernel)
  have h890 := hg 890 (.mul 109 112) (by decide +kernel)
  have h885 := hg 885 (.add 870 884) (by decide +kernel)
  have h884 := hg 884 (.mul 73 883) (by decide +kernel)
  have h883 := hg 883 (.mul 109 111) (by decide +kernel)
  have h870 := hg 870 (.add 857 869) (by decide +kernel)
  have h869 := hg 869 (.mul 14 18) (by decide +kernel)
  have h857 := hg 857 (.add 839 856) (by decide +kernel)
  have h856 := hg 856 (.mul 73 855) (by decide +kernel)
  have h855 := hg 855 (.mul 108 112) (by decide +kernel)
  have h839 := hg 839 (.mul 15 113) (by decide +kernel)
  have h779 := hg 779 (.add 756 778) (by decide +kernel)
  have h778 := hg 778 (.mul 74 775) (by decide +kernel)
  have h775 := hg 775 (.mul 12 94) (by decide +kernel)
  have h756 := hg 756 (.add 747 755) (by decide +kernel)
  have h755 := hg 755 (.mul 74 752) (by decide +kernel)
  have h752 := hg 752 (.mul 89 93) (by decide +kernel)
  have h747 := hg 747 (.add 736 746) (by decide +kernel)
  have h746 := hg 746 (.mul 73 745) (by decide +kernel)
  have h745 := hg 745 (.mul 12 93) (by decide +kernel)
  have h736 := hg 736 (.add 730 735) (by decide +kernel)
  have h735 := hg 735 (.mul 11 107) (by decide +kernel)
  have h730 := hg 730 (.add 721 729) (by decide +kernel)
  have h729 := hg 729 (.mul 74 726) (by decide +kernel)
  have h726 := hg 726 (.mul 4 106) (by decide +kernel)
  have h721 := hg 721 (.add 707 720) (by decide +kernel)
  have h720 := hg 720 (.mul 73 719) (by decide +kernel)
  have h719 := hg 719 (.mul 89 106) (by decide +kernel)
  have h707 := hg 707 (.add 695 706) (by decide +kernel)
  have h706 := hg 706 (.mul 7 10) (by decide +kernel)
  have h695 := hg 695 (.add 678 694) (by decide +kernel)
  have h694 := hg 694 (.mul 73 693) (by decide +kernel)
  have h693 := hg 693 (.mul 4 105) (by decide +kernel)
  have h678 := hg 678 (.mul 0 8) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h939 h938 h901 h900 h894 h893 h890 h885 h884 h883 h870 h869 h857 h856 h855 h839 h779 h778 h775 h756 h755 h752 h747 h746 h745 h736 h735 h730 h729 h726 h721 h720 h719 h707 h706 h695 h694 h693 h678 h75
  simp only [h939,h938,h901,h900,h894,h893,h890,h885,h884,h883,h870,h869,h857,h856,h855,h839,h779,h778,h775,h756,h755,h752,h747,h746,h745,h736,h735,h730,h729,h726,h721,h720,h719,h707,h706,h695,h694,h693,h678,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

end
end ChapterSixVolume
end

-- SevenDirectConeFVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeFRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[0]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (0:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (0:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (0:ℕ) := by
  change v 1003 = _
  have h1003 := hg 1003 (.add 28 967) (by decide +kernel)
  have h967 := hg 967 (.add 625 966) (by decide +kernel)
  have h966 := hg 966 (.mul 22 925) (by decide +kernel)
  simp only [graphOpReal] at h1003 h967 h966
  simp only [h1003,h967,h966]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[1]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (1:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (1:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (1:ℕ) := by
  change v 27 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[2]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (2:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (2:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (2:ℕ) := by
  change v 1004 = _
  have h1004 := hg 1004 (.add 26 969) (by decide +kernel)
  have h969 := hg 969 (.add 627 968) (by decide +kernel)
  have h968 := hg 968 (.mul 22 927) (by decide +kernel)
  simp only [graphOpReal] at h1004 h969 h968
  simp only [h1004,h969,h968]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[3]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (3:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (3:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (3:ℕ) := by
  change v 1005 = _
  have h1005 := hg 1005 (.add 963 971) (by decide +kernel)
  have h971 := hg 971 (.add 629 970) (by decide +kernel)
  have h970 := hg 970 (.mul 22 929) (by decide +kernel)
  simp only [graphOpReal] at h1005 h971 h970
  simp only [h1005,h971,h970]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[4]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (4:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (4:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (4:ℕ) := by
  change v 1006 = _
  have h1006 := hg 1006 (.add 25 973) (by decide +kernel)
  have h973 := hg 973 (.add 631 972) (by decide +kernel)
  have h972 := hg 972 (.mul 22 931) (by decide +kernel)
  simp only [graphOpReal] at h1006 h973 h972
  simp only [h1006,h973,h972]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[5]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (5:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (5:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (5:ℕ) := by
  change v 1007 = _
  have h1007 := hg 1007 (.add 964 975) (by decide +kernel)
  have h975 := hg 975 (.add 633 974) (by decide +kernel)
  have h974 := hg 974 (.mul 22 933) (by decide +kernel)
  simp only [graphOpReal] at h1007 h975 h974
  simp only [h1007,h975,h974]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[6]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (6:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (6:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (6:ℕ) := by
  change v 1008 = _
  have h1008 := hg 1008 (.add 965 977) (by decide +kernel)
  have h977 := hg 977 (.add 635 976) (by decide +kernel)
  have h976 := hg 976 (.mul 22 935) (by decide +kernel)
  simp only [graphOpReal] at h1008 h977 h976
  simp only [h1008,h977,h976]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[7]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (7:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (7:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (7:ℕ) := by
  change v 1009 = _
  have h1009 := hg 1009 (.add 960 979) (by decide +kernel)
  have h979 := hg 979 (.add 637 978) (by decide +kernel)
  have h978 := hg 978 (.mul 22 937) (by decide +kernel)
  simp only [graphOpReal] at h1009 h979 h978
  simp only [h1009,h979,h978]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[8]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (8:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (8:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (8:ℕ) := by
  change v 1010 = _
  have h1010 := hg 1010 (.add 24 981) (by decide +kernel)
  have h981 := hg 981 (.add 639 980) (by decide +kernel)
  have h980 := hg 980 (.mul 22 939) (by decide +kernel)
  simp only [graphOpReal] at h1010 h981 h980
  simp only [h1010,h981,h980]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[9]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (9:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (9:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (9:ℕ) := by
  change v 1011 = _
  have h1011 := hg 1011 (.add 961 983) (by decide +kernel)
  have h983 := hg 983 (.add 641 982) (by decide +kernel)
  have h982 := hg 982 (.mul 22 941) (by decide +kernel)
  simp only [graphOpReal] at h1011 h983 h982
  simp only [h1011,h983,h982]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[10]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (10:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (10:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (10:ℕ) := by
  change v 1012 = _
  have h1012 := hg 1012 (.add 962 985) (by decide +kernel)
  have h985 := hg 985 (.add 643 984) (by decide +kernel)
  have h984 := hg 984 (.mul 22 943) (by decide +kernel)
  simp only [graphOpReal] at h1012 h985 h984
  simp only [h1012,h985,h984]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[11]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (11:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (11:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (11:ℕ) := by
  change v 987 = _
  have h987 := hg 987 (.add 645 986) (by decide +kernel)
  have h986 := hg 986 (.mul 22 945) (by decide +kernel)
  simp only [graphOpReal] at h987 h986
  simp only [h987,h986]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[12]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (12:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (12:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (12:ℕ) := by
  change v 1013 = _
  have h1013 := hg 1013 (.add 23 989) (by decide +kernel)
  have h989 := hg 989 (.add 647 988) (by decide +kernel)
  have h988 := hg 988 (.mul 22 947) (by decide +kernel)
  simp only [graphOpReal] at h1013 h989 h988
  simp only [h1013,h989,h988]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[13]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (13:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (13:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (13:ℕ) := by
  change v 991 = _
  have h991 := hg 991 (.add 649 990) (by decide +kernel)
  have h990 := hg 990 (.mul 22 949) (by decide +kernel)
  simp only [graphOpReal] at h991 h990
  simp only [h991,h990]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[14]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (14:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (14:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (14:ℕ) := by
  change v 993 = _
  have h993 := hg 993 (.add 651 992) (by decide +kernel)
  have h992 := hg 992 (.mul 22 951) (by decide +kernel)
  simp only [graphOpReal] at h993 h992
  simp only [h993,h992]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow15 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[15]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (15:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (15:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (15:ℕ) := by
  change v 995 = _
  have h995 := hg 995 (.add 314 994) (by decide +kernel)
  have h994 := hg 994 (.mul 22 810) (by decide +kernel)
  simp only [graphOpReal] at h995 h994
  simp only [h995,h994]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[16]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (16:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (16:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (16:ℕ) := by
  change v 997 = _
  have h997 := hg 997 (.add 653 996) (by decide +kernel)
  have h996 := hg 996 (.mul 22 953) (by decide +kernel)
  simp only [graphOpReal] at h997 h996
  simp only [h997,h996]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow17 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[17]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (17:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (17:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (17:ℕ) := by
  change v 999 = _
  have h999 := hg 999 (.add 316 998) (by decide +kernel)
  have h998 := hg 998 (.mul 22 812) (by decide +kernel)
  simp only [graphOpReal] at h999 h998
  simp only [h999,h998]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow18 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[18]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (18:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (18:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (18:ℕ) := by
  change v 1001 = _
  have h1001 := hg 1001 (.add 317 1000) (by decide +kernel)
  have h1000 := hg 1000 (.mul 22 813) (by decide +kernel)
  simp only [graphOpReal] at h1001 h1000
  simp only [h1001,h1000]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow19 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[19]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (19:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (19:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (19:ℕ) := by
  change v 318 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow20 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[20]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (20:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (20:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (20:ℕ) := by
  change v 1002 = _
  have h1002 := hg 1002 (.add 22 319) (by decide +kernel)
  simp only [graphOpReal] at h1002
  simp only [h1002]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow21 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[21]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (21:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (21:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (21:ℕ) := by
  change v 320 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow22 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[22]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (22:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (22:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (22:ℕ) := by
  change v 321 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad]

theorem sevenConeFRow23 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[23]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (23:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (23:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (23:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad,sevenConeLitF,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeFRow24 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitF[24]! v = (sevenLiteralVec (n:=25) sevenConeLitA v) (24:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) (24:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) (24:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitA,sevenConeLitB,sevenConeLitO,zeroPad,sevenConeLitF,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeFActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=25) sevenConeLitF v =
      (fun i : Fin 25 => (sevenLiteralVec (n:=25) sevenConeLitA v) i + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenConeLitB v) i.val + zeroPad (sevenLiteralVec (n:=13) sevenConeLitO v) i.val) := by
  funext i
  fin_cases i
  · exact sevenConeFRow00 x v hg
  · exact sevenConeFRow01 x v hg
  · exact sevenConeFRow02 x v hg
  · exact sevenConeFRow03 x v hg
  · exact sevenConeFRow04 x v hg
  · exact sevenConeFRow05 x v hg
  · exact sevenConeFRow06 x v hg
  · exact sevenConeFRow07 x v hg
  · exact sevenConeFRow08 x v hg
  · exact sevenConeFRow09 x v hg
  · exact sevenConeFRow10 x v hg
  · exact sevenConeFRow11 x v hg
  · exact sevenConeFRow12 x v hg
  · exact sevenConeFRow13 x v hg
  · exact sevenConeFRow14 x v hg
  · exact sevenConeFRow15 x v hg
  · exact sevenConeFRow16 x v hg
  · exact sevenConeFRow17 x v hg
  · exact sevenConeFRow18 x v hg
  · exact sevenConeFRow19 x v hg
  · exact sevenConeFRow20 x v hg
  · exact sevenConeFRow21 x v hg
  · exact sevenConeFRow22 x v hg
  · exact sevenConeFRow23 x v hg
  · exact sevenConeFRow24 x v hg

#print axioms sevenConeFActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeGVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeGRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[0]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (0:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (0:ℕ) := by
  change v 1026 = _
  have h1026 := hg 1026 (.add 34 925) (by decide +kernel)
  simp only [graphOpReal] at h1026
  simp only [h1026]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[1]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (1:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (1:ℕ) := by
  change v 33 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[2]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (2:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (2:ℕ) := by
  change v 1027 = _
  have h1027 := hg 1027 (.add 32 927) (by decide +kernel)
  simp only [graphOpReal] at h1027
  simp only [h1027]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[3]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (3:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (3:ℕ) := by
  change v 1028 = _
  have h1028 := hg 1028 (.add 929 1023) (by decide +kernel)
  simp only [graphOpReal] at h1028
  simp only [h1028]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[4]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (4:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (4:ℕ) := by
  change v 1029 = _
  have h1029 := hg 1029 (.add 31 931) (by decide +kernel)
  simp only [graphOpReal] at h1029
  simp only [h1029]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[5]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (5:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (5:ℕ) := by
  change v 1030 = _
  have h1030 := hg 1030 (.add 933 1024) (by decide +kernel)
  simp only [graphOpReal] at h1030
  simp only [h1030]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[6]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (6:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (6:ℕ) := by
  change v 1031 = _
  have h1031 := hg 1031 (.add 935 1025) (by decide +kernel)
  simp only [graphOpReal] at h1031
  simp only [h1031]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[7]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (7:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (7:ℕ) := by
  change v 1032 = _
  have h1032 := hg 1032 (.add 937 1020) (by decide +kernel)
  simp only [graphOpReal] at h1032
  simp only [h1032]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[8]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (8:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (8:ℕ) := by
  change v 1033 = _
  have h1033 := hg 1033 (.add 30 939) (by decide +kernel)
  simp only [graphOpReal] at h1033
  simp only [h1033]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[9]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (9:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (9:ℕ) := by
  change v 1034 = _
  have h1034 := hg 1034 (.add 941 1021) (by decide +kernel)
  simp only [graphOpReal] at h1034
  simp only [h1034]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[10]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (10:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (10:ℕ) := by
  change v 1035 = _
  have h1035 := hg 1035 (.add 943 1022) (by decide +kernel)
  simp only [graphOpReal] at h1035
  simp only [h1035]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow11 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[11]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (11:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (11:ℕ) := by
  change v 945 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[12]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (12:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (12:ℕ) := by
  change v 1036 = _
  have h1036 := hg 1036 (.add 29 947) (by decide +kernel)
  simp only [graphOpReal] at h1036
  simp only [h1036]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow13 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[13]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (13:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (13:ℕ) := by
  change v 949 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow14 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[14]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (14:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (14:ℕ) := by
  change v 951 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow15 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[15]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (15:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (15:ℕ) := by
  change v 810 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow16 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[16]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (16:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (16:ℕ) := by
  change v 953 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow17 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[17]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (17:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (17:ℕ) := by
  change v 812 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow18 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[18]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (18:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (18:ℕ) := by
  change v 813 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad]

theorem sevenConeGRow19 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[19]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (19:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (19:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad,sevenConeLitG,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeGRow20 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitG[20]! v = (sevenLiteralVec (n:=21) sevenConeLitB v) (20:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) (20:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitB,sevenConeLitP,zeroPad,sevenConeLitG,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeGActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=21) sevenConeLitG v =
      (fun i : Fin 21 => (sevenLiteralVec (n:=21) sevenConeLitB v) i + zeroPad (sevenLiteralVec (n:=13) sevenConeLitP v) i.val) := by
  funext i
  fin_cases i
  · exact sevenConeGRow00 x v hg
  · exact sevenConeGRow01 x v hg
  · exact sevenConeGRow02 x v hg
  · exact sevenConeGRow03 x v hg
  · exact sevenConeGRow04 x v hg
  · exact sevenConeGRow05 x v hg
  · exact sevenConeGRow06 x v hg
  · exact sevenConeGRow07 x v hg
  · exact sevenConeGRow08 x v hg
  · exact sevenConeGRow09 x v hg
  · exact sevenConeGRow10 x v hg
  · exact sevenConeGRow11 x v hg
  · exact sevenConeGRow12 x v hg
  · exact sevenConeGRow13 x v hg
  · exact sevenConeGRow14 x v hg
  · exact sevenConeGRow15 x v hg
  · exact sevenConeGRow16 x v hg
  · exact sevenConeGRow17 x v hg
  · exact sevenConeGRow18 x v hg
  · exact sevenConeGRow19 x v hg
  · exact sevenConeGRow20 x v hg

#print axioms sevenConeGActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeFGMergedPart00.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeFGRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[0]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (0:ℕ) := by
  change v 1062 = _
  have h1062 := hg 1062 (.add 1037 1061) (by decide +kernel)
  have h1061 := hg 1061 (.mul 74 1058) (by decide +kernel)
  have h1058 := hg 1058 (.mul 27 33) (by decide +kernel)
  have h1037 := hg 1037 (.mul 1003 1026) (by decide +kernel)
  simp only [graphOpReal] at h1062 h1061 h1058 h1037
  simp only [h1062,h1061,h1058,h1037]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[1]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (1:ℕ) := by
  change v 1057 = _
  have h1057 := hg 1057 (.add 1038 1056) (by decide +kernel)
  have h1056 := hg 1056 (.mul 27 1026) (by decide +kernel)
  have h1038 := hg 1038 (.mul 33 1003) (by decide +kernel)
  simp only [graphOpReal] at h1057 h1056 h1038
  simp only [h1057,h1056,h1038]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[2]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (2:ℕ) := by
  change v 1164 = _
  have h1164 := hg 1164 (.add 1121 1163) (by decide +kernel)
  have h1163 := hg 1163 (.mul 74 1160) (by decide +kernel)
  have h1160 := hg 1160 (.mul 33 1005) (by decide +kernel)
  have h1121 := hg 1121 (.add 1069 1120) (by decide +kernel)
  have h1120 := hg 1120 (.mul 1004 1026) (by decide +kernel)
  have h1069 := hg 1069 (.add 1060 1068) (by decide +kernel)
  have h1068 := hg 1068 (.mul 74 1065) (by decide +kernel)
  have h1065 := hg 1065 (.mul 27 1028) (by decide +kernel)
  have h1060 := hg 1060 (.add 1039 1059) (by decide +kernel)
  have h1059 := hg 1059 (.mul 73 1058) (by decide +kernel)
  have h1058 := hg 1058 (.mul 27 33) (by decide +kernel)
  have h1039 := hg 1039 (.mul 1003 1027) (by decide +kernel)
  simp only [graphOpReal] at h1164 h1163 h1160 h1121 h1120 h1069 h1068 h1065 h1060 h1059 h1058 h1039
  simp only [h1164,h1163,h1160,h1121,h1120,h1069,h1068,h1065,h1060,h1059,h1058,h1039]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[3]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (3:ℕ) := by
  change v 1159 = _
  have h1159 := hg 1159 (.add 1123 1158) (by decide +kernel)
  have h1158 := hg 1158 (.mul 1005 1026) (by decide +kernel)
  have h1123 := hg 1123 (.add 1064 1122) (by decide +kernel)
  have h1122 := hg 1122 (.mul 33 1004) (by decide +kernel)
  have h1064 := hg 1064 (.add 1040 1063) (by decide +kernel)
  have h1063 := hg 1063 (.mul 27 1027) (by decide +kernel)
  have h1040 := hg 1040 (.mul 1003 1028) (by decide +kernel)
  simp only [graphOpReal] at h1159 h1158 h1123 h1122 h1064 h1063 h1040
  simp only [h1159,h1158,h1123,h1122,h1064,h1063,h1040]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[4]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (4:ℕ) := by
  change v 1267 = _
  have h1267 := hg 1267 (.add 1224 1266) (by decide +kernel)
  have h1266 := hg 1266 (.mul 74 1263) (by decide +kernel)
  have h1263 := hg 1263 (.mul 33 1007) (by decide +kernel)
  have h1224 := hg 1224 (.add 1171 1223) (by decide +kernel)
  have h1223 := hg 1223 (.mul 1006 1026) (by decide +kernel)
  have h1171 := hg 1171 (.add 1162 1170) (by decide +kernel)
  have h1170 := hg 1170 (.mul 74 1167) (by decide +kernel)
  have h1167 := hg 1167 (.mul 1005 1028) (by decide +kernel)
  have h1162 := hg 1162 (.add 1125 1161) (by decide +kernel)
  have h1161 := hg 1161 (.mul 73 1160) (by decide +kernel)
  have h1160 := hg 1160 (.mul 33 1005) (by decide +kernel)
  have h1125 := hg 1125 (.add 1076 1124) (by decide +kernel)
  have h1124 := hg 1124 (.mul 1004 1027) (by decide +kernel)
  have h1076 := hg 1076 (.add 1067 1075) (by decide +kernel)
  have h1075 := hg 1075 (.mul 74 1072) (by decide +kernel)
  have h1072 := hg 1072 (.mul 27 1030) (by decide +kernel)
  have h1067 := hg 1067 (.add 1041 1066) (by decide +kernel)
  have h1066 := hg 1066 (.mul 73 1065) (by decide +kernel)
  have h1065 := hg 1065 (.mul 27 1028) (by decide +kernel)
  have h1041 := hg 1041 (.mul 1003 1029) (by decide +kernel)
  simp only [graphOpReal] at h1267 h1266 h1263 h1224 h1223 h1171 h1170 h1167 h1162 h1161 h1160 h1125 h1124 h1076 h1075 h1072 h1067 h1066 h1065 h1041
  simp only [h1267,h1266,h1263,h1224,h1223,h1171,h1170,h1167,h1162,h1161,h1160,h1125,h1124,h1076,h1075,h1072,h1067,h1066,h1065,h1041]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[5]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (5:ℕ) := by
  change v 1262 = _
  have h1262 := hg 1262 (.add 1226 1261) (by decide +kernel)
  have h1261 := hg 1261 (.mul 1007 1026) (by decide +kernel)
  have h1226 := hg 1226 (.add 1166 1225) (by decide +kernel)
  have h1225 := hg 1225 (.mul 33 1006) (by decide +kernel)
  have h1166 := hg 1166 (.add 1127 1165) (by decide +kernel)
  have h1165 := hg 1165 (.mul 1005 1027) (by decide +kernel)
  have h1127 := hg 1127 (.add 1071 1126) (by decide +kernel)
  have h1126 := hg 1126 (.mul 1004 1028) (by decide +kernel)
  have h1071 := hg 1071 (.add 1042 1070) (by decide +kernel)
  have h1070 := hg 1070 (.mul 27 1029) (by decide +kernel)
  have h1042 := hg 1042 (.mul 1003 1030) (by decide +kernel)
  simp only [graphOpReal] at h1262 h1261 h1226 h1225 h1166 h1165 h1127 h1126 h1071 h1070 h1042
  simp only [h1262,h1261,h1226,h1225,h1166,h1165,h1127,h1126,h1071,h1070,h1042]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[6]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (6:ℕ) := by
  change v 1370 = _
  have h1370 := hg 1370 (.add 1327 1369) (by decide +kernel)
  have h1369 := hg 1369 (.mul 74 1366) (by decide +kernel)
  have h1366 := hg 1366 (.mul 33 1009) (by decide +kernel)
  have h1327 := hg 1327 (.add 1274 1326) (by decide +kernel)
  have h1326 := hg 1326 (.mul 1008 1026) (by decide +kernel)
  have h1274 := hg 1274 (.add 1265 1273) (by decide +kernel)
  have h1273 := hg 1273 (.mul 74 1270) (by decide +kernel)
  have h1270 := hg 1270 (.mul 1007 1028) (by decide +kernel)
  have h1265 := hg 1265 (.add 1228 1264) (by decide +kernel)
  have h1264 := hg 1264 (.mul 73 1263) (by decide +kernel)
  have h1263 := hg 1263 (.mul 33 1007) (by decide +kernel)
  have h1228 := hg 1228 (.add 1178 1227) (by decide +kernel)
  have h1227 := hg 1227 (.mul 1006 1027) (by decide +kernel)
  have h1178 := hg 1178 (.add 1169 1177) (by decide +kernel)
  have h1177 := hg 1177 (.mul 74 1174) (by decide +kernel)
  have h1174 := hg 1174 (.mul 1005 1030) (by decide +kernel)
  have h1169 := hg 1169 (.add 1129 1168) (by decide +kernel)
  have h1168 := hg 1168 (.mul 73 1167) (by decide +kernel)
  have h1167 := hg 1167 (.mul 1005 1028) (by decide +kernel)
  have h1129 := hg 1129 (.add 1083 1128) (by decide +kernel)
  have h1128 := hg 1128 (.mul 1004 1029) (by decide +kernel)
  have h1083 := hg 1083 (.add 1074 1082) (by decide +kernel)
  have h1082 := hg 1082 (.mul 74 1079) (by decide +kernel)
  have h1079 := hg 1079 (.mul 27 1032) (by decide +kernel)
  have h1074 := hg 1074 (.add 1043 1073) (by decide +kernel)
  have h1073 := hg 1073 (.mul 73 1072) (by decide +kernel)
  have h1072 := hg 1072 (.mul 27 1030) (by decide +kernel)
  have h1043 := hg 1043 (.mul 1003 1031) (by decide +kernel)
  simp only [graphOpReal] at h1370 h1369 h1366 h1327 h1326 h1274 h1273 h1270 h1265 h1264 h1263 h1228 h1227 h1178 h1177 h1174 h1169 h1168 h1167 h1129 h1128 h1083 h1082 h1079 h1074 h1073 h1072 h1043
  simp only [h1370,h1369,h1366,h1327,h1326,h1274,h1273,h1270,h1265,h1264,h1263,h1228,h1227,h1178,h1177,h1174,h1169,h1168,h1167,h1129,h1128,h1083,h1082,h1079,h1074,h1073,h1072,h1043]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[7]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (7:ℕ) := by
  change v 1365 = _
  have h1365 := hg 1365 (.add 1329 1364) (by decide +kernel)
  have h1364 := hg 1364 (.mul 1009 1026) (by decide +kernel)
  have h1329 := hg 1329 (.add 1269 1328) (by decide +kernel)
  have h1328 := hg 1328 (.mul 33 1008) (by decide +kernel)
  have h1269 := hg 1269 (.add 1230 1268) (by decide +kernel)
  have h1268 := hg 1268 (.mul 1007 1027) (by decide +kernel)
  have h1230 := hg 1230 (.add 1173 1229) (by decide +kernel)
  have h1229 := hg 1229 (.mul 1006 1028) (by decide +kernel)
  have h1173 := hg 1173 (.add 1131 1172) (by decide +kernel)
  have h1172 := hg 1172 (.mul 1005 1029) (by decide +kernel)
  have h1131 := hg 1131 (.add 1078 1130) (by decide +kernel)
  have h1130 := hg 1130 (.mul 1004 1030) (by decide +kernel)
  have h1078 := hg 1078 (.add 1044 1077) (by decide +kernel)
  have h1077 := hg 1077 (.mul 27 1031) (by decide +kernel)
  have h1044 := hg 1044 (.mul 1003 1032) (by decide +kernel)
  simp only [graphOpReal] at h1365 h1364 h1329 h1328 h1269 h1268 h1230 h1229 h1173 h1172 h1131 h1130 h1078 h1077 h1044
  simp only [h1365,h1364,h1329,h1328,h1269,h1268,h1230,h1229,h1173,h1172,h1131,h1130,h1078,h1077,h1044]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[8]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (8:ℕ) := by
  change v 1473 = _
  have h1473 := hg 1473 (.add 1430 1472) (by decide +kernel)
  have h1472 := hg 1472 (.mul 74 1469) (by decide +kernel)
  have h1469 := hg 1469 (.mul 33 1011) (by decide +kernel)
  have h1430 := hg 1430 (.add 1377 1429) (by decide +kernel)
  have h1429 := hg 1429 (.mul 1010 1026) (by decide +kernel)
  have h1377 := hg 1377 (.add 1368 1376) (by decide +kernel)
  have h1376 := hg 1376 (.mul 74 1373) (by decide +kernel)
  have h1373 := hg 1373 (.mul 1009 1028) (by decide +kernel)
  have h1368 := hg 1368 (.add 1331 1367) (by decide +kernel)
  have h1367 := hg 1367 (.mul 73 1366) (by decide +kernel)
  have h1366 := hg 1366 (.mul 33 1009) (by decide +kernel)
  have h1331 := hg 1331 (.add 1281 1330) (by decide +kernel)
  have h1330 := hg 1330 (.mul 1008 1027) (by decide +kernel)
  have h1281 := hg 1281 (.add 1272 1280) (by decide +kernel)
  have h1280 := hg 1280 (.mul 74 1277) (by decide +kernel)
  have h1277 := hg 1277 (.mul 1007 1030) (by decide +kernel)
  have h1272 := hg 1272 (.add 1232 1271) (by decide +kernel)
  have h1271 := hg 1271 (.mul 73 1270) (by decide +kernel)
  have h1270 := hg 1270 (.mul 1007 1028) (by decide +kernel)
  have h1232 := hg 1232 (.add 1185 1231) (by decide +kernel)
  have h1231 := hg 1231 (.mul 1006 1029) (by decide +kernel)
  have h1185 := hg 1185 (.add 1176 1184) (by decide +kernel)
  have h1184 := hg 1184 (.mul 74 1181) (by decide +kernel)
  have h1181 := hg 1181 (.mul 1005 1032) (by decide +kernel)
  have h1176 := hg 1176 (.add 1133 1175) (by decide +kernel)
  have h1175 := hg 1175 (.mul 73 1174) (by decide +kernel)
  have h1174 := hg 1174 (.mul 1005 1030) (by decide +kernel)
  have h1133 := hg 1133 (.add 1090 1132) (by decide +kernel)
  have h1132 := hg 1132 (.mul 1004 1031) (by decide +kernel)
  have h1090 := hg 1090 (.add 1081 1089) (by decide +kernel)
  have h1089 := hg 1089 (.mul 74 1086) (by decide +kernel)
  have h1086 := hg 1086 (.mul 27 1034) (by decide +kernel)
  have h1081 := hg 1081 (.add 1045 1080) (by decide +kernel)
  have h1080 := hg 1080 (.mul 73 1079) (by decide +kernel)
  have h1079 := hg 1079 (.mul 27 1032) (by decide +kernel)
  have h1045 := hg 1045 (.mul 1003 1033) (by decide +kernel)
  simp only [graphOpReal] at h1473 h1472 h1469 h1430 h1429 h1377 h1376 h1373 h1368 h1367 h1366 h1331 h1330 h1281 h1280 h1277 h1272 h1271 h1270 h1232 h1231 h1185 h1184 h1181 h1176 h1175 h1174 h1133 h1132 h1090 h1089 h1086 h1081 h1080 h1079 h1045
  simp only [h1473,h1472,h1469,h1430,h1429,h1377,h1376,h1373,h1368,h1367,h1366,h1331,h1330,h1281,h1280,h1277,h1272,h1271,h1270,h1232,h1231,h1185,h1184,h1181,h1176,h1175,h1174,h1133,h1132,h1090,h1089,h1086,h1081,h1080,h1079,h1045]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[9]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (9:ℕ) := by
  change v 1468 = _
  have h1468 := hg 1468 (.add 1432 1467) (by decide +kernel)
  have h1467 := hg 1467 (.mul 1011 1026) (by decide +kernel)
  have h1432 := hg 1432 (.add 1372 1431) (by decide +kernel)
  have h1431 := hg 1431 (.mul 33 1010) (by decide +kernel)
  have h1372 := hg 1372 (.add 1333 1371) (by decide +kernel)
  have h1371 := hg 1371 (.mul 1009 1027) (by decide +kernel)
  have h1333 := hg 1333 (.add 1276 1332) (by decide +kernel)
  have h1332 := hg 1332 (.mul 1008 1028) (by decide +kernel)
  have h1276 := hg 1276 (.add 1234 1275) (by decide +kernel)
  have h1275 := hg 1275 (.mul 1007 1029) (by decide +kernel)
  have h1234 := hg 1234 (.add 1180 1233) (by decide +kernel)
  have h1233 := hg 1233 (.mul 1006 1030) (by decide +kernel)
  have h1180 := hg 1180 (.add 1135 1179) (by decide +kernel)
  have h1179 := hg 1179 (.mul 1005 1031) (by decide +kernel)
  have h1135 := hg 1135 (.add 1085 1134) (by decide +kernel)
  have h1134 := hg 1134 (.mul 1004 1032) (by decide +kernel)
  have h1085 := hg 1085 (.add 1046 1084) (by decide +kernel)
  have h1084 := hg 1084 (.mul 27 1033) (by decide +kernel)
  have h1046 := hg 1046 (.mul 1003 1034) (by decide +kernel)
  simp only [graphOpReal] at h1468 h1467 h1432 h1431 h1372 h1371 h1333 h1332 h1276 h1275 h1234 h1233 h1180 h1179 h1135 h1134 h1085 h1084 h1046
  simp only [h1468,h1467,h1432,h1431,h1372,h1371,h1333,h1332,h1276,h1275,h1234,h1233,h1180,h1179,h1135,h1134,h1085,h1084,h1046]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[10]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (10:ℕ) := by
  change v 1576 = _
  have h1576 := hg 1576 (.add 1533 1575) (by decide +kernel)
  have h1575 := hg 1575 (.mul 74 1572) (by decide +kernel)
  have h1572 := hg 1572 (.mul 33 987) (by decide +kernel)
  have h1533 := hg 1533 (.add 1480 1532) (by decide +kernel)
  have h1532 := hg 1532 (.mul 1012 1026) (by decide +kernel)
  have h1480 := hg 1480 (.add 1471 1479) (by decide +kernel)
  have h1479 := hg 1479 (.mul 74 1476) (by decide +kernel)
  have h1476 := hg 1476 (.mul 1011 1028) (by decide +kernel)
  have h1471 := hg 1471 (.add 1434 1470) (by decide +kernel)
  have h1470 := hg 1470 (.mul 73 1469) (by decide +kernel)
  have h1469 := hg 1469 (.mul 33 1011) (by decide +kernel)
  have h1434 := hg 1434 (.add 1384 1433) (by decide +kernel)
  have h1433 := hg 1433 (.mul 1010 1027) (by decide +kernel)
  have h1384 := hg 1384 (.add 1375 1383) (by decide +kernel)
  have h1383 := hg 1383 (.mul 74 1380) (by decide +kernel)
  have h1380 := hg 1380 (.mul 1009 1030) (by decide +kernel)
  have h1375 := hg 1375 (.add 1335 1374) (by decide +kernel)
  have h1374 := hg 1374 (.mul 73 1373) (by decide +kernel)
  have h1373 := hg 1373 (.mul 1009 1028) (by decide +kernel)
  have h1335 := hg 1335 (.add 1288 1334) (by decide +kernel)
  have h1334 := hg 1334 (.mul 1008 1029) (by decide +kernel)
  have h1288 := hg 1288 (.add 1279 1287) (by decide +kernel)
  have h1287 := hg 1287 (.mul 74 1284) (by decide +kernel)
  have h1284 := hg 1284 (.mul 1007 1032) (by decide +kernel)
  have h1279 := hg 1279 (.add 1236 1278) (by decide +kernel)
  have h1278 := hg 1278 (.mul 73 1277) (by decide +kernel)
  have h1277 := hg 1277 (.mul 1007 1030) (by decide +kernel)
  have h1236 := hg 1236 (.add 1192 1235) (by decide +kernel)
  have h1235 := hg 1235 (.mul 1006 1031) (by decide +kernel)
  have h1192 := hg 1192 (.add 1183 1191) (by decide +kernel)
  have h1191 := hg 1191 (.mul 74 1188) (by decide +kernel)
  have h1188 := hg 1188 (.mul 1005 1034) (by decide +kernel)
  have h1183 := hg 1183 (.add 1137 1182) (by decide +kernel)
  have h1182 := hg 1182 (.mul 73 1181) (by decide +kernel)
  have h1181 := hg 1181 (.mul 1005 1032) (by decide +kernel)
  have h1137 := hg 1137 (.add 1097 1136) (by decide +kernel)
  have h1136 := hg 1136 (.mul 1004 1033) (by decide +kernel)
  have h1097 := hg 1097 (.add 1088 1096) (by decide +kernel)
  have h1096 := hg 1096 (.mul 74 1093) (by decide +kernel)
  have h1093 := hg 1093 (.mul 27 945) (by decide +kernel)
  have h1088 := hg 1088 (.add 1047 1087) (by decide +kernel)
  have h1087 := hg 1087 (.mul 73 1086) (by decide +kernel)
  have h1086 := hg 1086 (.mul 27 1034) (by decide +kernel)
  have h1047 := hg 1047 (.mul 1003 1035) (by decide +kernel)
  simp only [graphOpReal] at h1576 h1575 h1572 h1533 h1532 h1480 h1479 h1476 h1471 h1470 h1469 h1434 h1433 h1384 h1383 h1380 h1375 h1374 h1373 h1335 h1334 h1288 h1287 h1284 h1279 h1278 h1277 h1236 h1235 h1192 h1191 h1188 h1183 h1182 h1181 h1137 h1136 h1097 h1096 h1093 h1088 h1087 h1086 h1047
  simp only [h1576,h1575,h1572,h1533,h1532,h1480,h1479,h1476,h1471,h1470,h1469,h1434,h1433,h1384,h1383,h1380,h1375,h1374,h1373,h1335,h1334,h1288,h1287,h1284,h1279,h1278,h1277,h1236,h1235,h1192,h1191,h1188,h1183,h1182,h1181,h1137,h1136,h1097,h1096,h1093,h1088,h1087,h1086,h1047]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

end
end ChapterSixVolume
end
