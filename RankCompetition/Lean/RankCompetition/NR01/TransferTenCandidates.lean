module

public import RankCompetition.NR01.TransferTenBlocks0
public import RankCompetition.NR01.TransferTenBlocks1
public import RankCompetition.NR01.TransferTenBlocks2
public import RankCompetition.NR01.TransferTenBlocks3
public import RankCompetition.NR01.TransferTenBlocks4
public import RankCompetition.NR01.TransferTenBlocks5
public import RankCompetition.NR01.TransferTenBlocks6
public import RankCompetition.NR01.TransferTenBlocks7

/-! The two tables have the same row order as the first 139
nine-label support lists. The numbers 40 and 42 refer to
vertex counts before deletion of a label. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten

def Table.data40 : List (List (ℕ × ℕ)) := [
  Table.row40_0,Table.row40_1,Table.row40_2,Table.row40_3,Table.row40_4,
  Table.row40_5,Table.row40_6,Table.row40_7,Table.row40_8,Table.row40_9,
  Table.row40_10,Table.row40_11,Table.row40_12,Table.row40_13,Table.row40_14,
  Table.row40_15,Table.row40_16,Table.row40_17,Table.row40_18,Table.row40_19,
  Table.row40_20,Table.row40_21,Table.row40_22,Table.row40_23,Table.row40_24,
  Table.row40_25,Table.row40_26,Table.row40_27,Table.row40_28,Table.row40_29,
  Table.row40_30,Table.row40_31,Table.row40_32,Table.row40_33,Table.row40_34,
  Table.row40_35,Table.row40_36,Table.row40_37,Table.row40_38,Table.row40_39,
  Table.row40_40,Table.row40_41,Table.row40_42,Table.row40_43,Table.row40_44,
  Table.row40_45,Table.row40_46,Table.row40_47,Table.row40_48,Table.row40_49,
  Table.row40_50,Table.row40_51,Table.row40_52,Table.row40_53,Table.row40_54,
  Table.row40_55,Table.row40_56,Table.row40_57,Table.row40_58,Table.row40_59,
  Table.row40_60,Table.row40_61,Table.row40_62,Table.row40_63,Table.row40_64,
  Table.row40_65,Table.row40_66,Table.row40_67,Table.row40_68,Table.row40_69,
  Table.row40_70,Table.row40_71,Table.row40_72,Table.row40_73,Table.row40_74,
  Table.row40_75,Table.row40_76,Table.row40_77,Table.row40_78,Table.row40_79,
  Table.row40_80,Table.row40_81,Table.row40_82,Table.row40_83,Table.row40_84,
  Table.row40_85,Table.row40_86,Table.row40_87,Table.row40_88,Table.row40_89,
  Table.row40_90,Table.row40_91,Table.row40_92,Table.row40_93,Table.row40_94,
  Table.row40_95,Table.row40_96,Table.row40_97,Table.row40_98,Table.row40_99,
  Table.row40_100,Table.row40_101,Table.row40_102,Table.row40_103,Table.row40_104,
  Table.row40_105,Table.row40_106,Table.row40_107,Table.row40_108,Table.row40_109,
  Table.row40_110,Table.row40_111,Table.row40_112,Table.row40_113,Table.row40_114,
  Table.row40_115,Table.row40_116,Table.row40_117,Table.row40_118,Table.row40_119,
  Table.row40_120,Table.row40_121,Table.row40_122,Table.row40_123,Table.row40_124,
  Table.row40_125,Table.row40_126,Table.row40_127,Table.row40_128,Table.row40_129,
  Table.row40_130,Table.row40_131,Table.row40_132,Table.row40_133,Table.row40_134,
  Table.row40_135,Table.row40_136,Table.row40_137,Table.row40_138]

def Table.data42 : List (List (ℕ × ℕ)) := [
  Table.row42_0,Table.row42_1,Table.row42_2,Table.row42_3,Table.row42_4,
  Table.row42_5,Table.row42_6,Table.row42_7,Table.row42_8,Table.row42_9,
  Table.row42_10,Table.row42_11,Table.row42_12,Table.row42_13,Table.row42_14,
  Table.row42_15,Table.row42_16,Table.row42_17,Table.row42_18,Table.row42_19,
  Table.row42_20,Table.row42_21,Table.row42_22,Table.row42_23,Table.row42_24,
  Table.row42_25,Table.row42_26,Table.row42_27,Table.row42_28,Table.row42_29,
  Table.row42_30,Table.row42_31,Table.row42_32,Table.row42_33,Table.row42_34,
  Table.row42_35,Table.row42_36,Table.row42_37,Table.row42_38,Table.row42_39,
  Table.row42_40,Table.row42_41,Table.row42_42,Table.row42_43,Table.row42_44,
  Table.row42_45,Table.row42_46,Table.row42_47,Table.row42_48,Table.row42_49,
  Table.row42_50,Table.row42_51,Table.row42_52,Table.row42_53,Table.row42_54,
  Table.row42_55,Table.row42_56,Table.row42_57,Table.row42_58,Table.row42_59,
  Table.row42_60,Table.row42_61,Table.row42_62,Table.row42_63,Table.row42_64,
  Table.row42_65,Table.row42_66,Table.row42_67,Table.row42_68,Table.row42_69,
  Table.row42_70,Table.row42_71,Table.row42_72,Table.row42_73,Table.row42_74,
  Table.row42_75,Table.row42_76,Table.row42_77,Table.row42_78,Table.row42_79,
  Table.row42_80,Table.row42_81,Table.row42_82,Table.row42_83,Table.row42_84,
  Table.row42_85,Table.row42_86,Table.row42_87,Table.row42_88,Table.row42_89,
  Table.row42_90,Table.row42_91,Table.row42_92,Table.row42_93,Table.row42_94,
  Table.row42_95,Table.row42_96,Table.row42_97,Table.row42_98,Table.row42_99,
  Table.row42_100,Table.row42_101,Table.row42_102,Table.row42_103,Table.row42_104,
  Table.row42_105,Table.row42_106,Table.row42_107,Table.row42_108,Table.row42_109,
  Table.row42_110,Table.row42_111,Table.row42_112,Table.row42_113,Table.row42_114,
  Table.row42_115,Table.row42_116,Table.row42_117,Table.row42_118,Table.row42_119,
  Table.row42_120,Table.row42_121,Table.row42_122,Table.row42_123,Table.row42_124,
  Table.row42_125,Table.row42_126,Table.row42_127,Table.row42_128,Table.row42_129,
  Table.row42_130,Table.row42_131,Table.row42_132,Table.row42_133,Table.row42_134,
  Table.row42_135,Table.row42_136,Table.row42_137,Table.row42_138]

def blocks (p F : ℕ) : List (ℕ × ℕ) :=
  (if F == 40 then Table.data40 else Table.data42)[p]?.getD []

def unpackBlock (b : ℕ × ℕ) : List ℕ :=
  (List.range b.1).map fun i => (b.2 >>> (32*i)) % 2^32

def candidates (p F : ℕ) : List ℕ :=
  (blocks p F).flatMap unpackBlock

end RankCompetition.NR01.Odd.Ten
