theory Small_Dimension_Pairs
  imports Certified_Pairs
begin

section \<open>Pairs of unital channels in dimensions six to nine\<close>

text \<open>For each $d$ the lists give $g$ times the Gram matrix of $v_0,\dots,v_{d-1}$, a multiple of its inverse, the matrices of $NV^*$ for
the two channels, the vectors $N^iv_i$, the combinations that relate the two sequences, and a functional that vanishes on the last
system of the first channel but not on that of the second.\<close>

definition gram_6 :: "int list list" where
  "gram_6 =
    [[12, 0, 0, 4, 0, 3], [0, 12, 0, 0, 4, 0], [0, 0, 12, 0, 0, 4], [4, 0, 0, 12, 0, 0], [0, 4, 0, 0, 12, 0], [3, 0, 4, 0, 0,
    12]]"

definition inverse_6 :: "int list list" where
  "inverse_6 =
    [[3072, 0, 288, (-1024), 0, (-864)], [0, 2829, 0, 0, (-943), 0], [288, 0, 2856, (-96), 0, (-1024)], [(-1024), 0, (-96),
    2856, 0, 288], [0, (-943), 0, 0, 2829, 0], [(-864), 0, (-1024), 288, 0, 3072]]"

definition first_6 :: "int list list" where
  "first_6 =
    [[0, 0, 0, 0, 0, 32], [32, 0, 0, 0, 0, 9], [0, 32, 0, 0, 0, 3], [0, 0, 32, 0, 0, 0], [0, 0, 0, 32, 0, (-3)], [0, 0, 0, 0,
    32, (-9)]]"

definition second_6 :: "int list list" where
  "second_6 =
    [[0, 0, 0, 0, 0, 32], [32, 0, 0, 0, 0, 9], [0, (-32), 0, 0, 0, 3], [0, 0, 32, 0, 0, 0], [0, 0, 0, 32, 0, (-3)], [0, 0, 0,
    0, (-32), (-9)]]"

definition orbit_6 :: "int list list" where
  "orbit_6 =
    [[1, 0, 0, 0, 0, 0], [0, 32, 0, 0, 0, 0], [0, 0, 1024, 0, 0, 0], [0, 0, 0, 32768, 0, 0], [0, 0, 0, 0, 1048576, 0], [0, 0,
    0, 0, 0, 33554432], [1073741824, 301989888, 100663296, 0, (-100663296), (-301989888)], [(-9663676416), 31641829376,
    8757706752, 3221225472, 905969664, (-503316480)]]"

definition orbit'_6 :: "int list list" where
  "orbit'_6 =
    [[1, 0, 0, 0, 0, 0], [0, 32, 0, 0, 0, 0], [0, 0, (-1024), 0, 0, 0], [0, 0, 0, (-32768), 0, 0], [0, 0, 0, 0, (-1048576), 0],
    [0, 0, 0, 0, 0, 33554432], [1073741824, 301989888, 100663296, 0, (-100663296), (-301989888)], [(-9663676416), 31641829376,
    (-10569646080), 3221225472, 905969664, 5939134464]]"

definition incidence_6 :: "bool list" where
  "incidence_6 =
    [True, False, False, True, False, True, True, True]"

definition combination_6 :: "(int \<times> (nat \<times> int) list) list" where
  "combination_6 =
    [(1, [(0, 1)]), (1, [(1, 1)]), (1, [(2, (-1))]), (1, [(3, (-1))]), (1, [(4, (-1))]), (1, [(5, 1)]), (1, [(6, 1)])]"

definition combination'_6 :: "(int \<times> (nat \<times> int) list) list" where
  "combination'_6 =
    [(1, [(0, 1)]), (1, [(1, 1)]), (1, [(2, (-1))]), (1, [(3, (-1))]), (1, [(4, (-1))]), (1, [(5, 1)]), (1, [(6, 1)])]"

definition functional_6 :: "(nat \<times> nat \<times> int) list" where
  "functional_6 =
    [(5, 4, 96), (3, 4, 15), (4, 3, (-15)), (4, 5, (-96)), (5, 3, 5), (3, 5, (-5))]"

theorem pair_dimension_6: "\<exists>(A :: bool \<Rightarrow> complex ^ 6 ^ 6) (B :: bool \<Rightarrow> complex ^ 6 ^ 6). channel A \<and> unital A \<and> channel B \<and> unital B \<and>
    (\<forall>k<8. power_system A k = power_system B k) \<and> power_system A 8 \<noteq> power_system B 8"
proof (rule certified_pair)
  show "CARD(6) = 6" by simp
  show "gram_certificate 6 12 gram_6 30176 inverse_6" by code_simp
  show "orbit_certificate 6 gram_6 32 first_6 8 orbit_6 incidence_6" by code_simp
  show "orbit_certificate 6 gram_6 32 second_6 8 orbit'_6 incidence_6" by code_simp
  show "combination_certificate 6 8 orbit_6 orbit'_6 incidence_6 combination_6" by code_simp
  show "combination_certificate 6 8 orbit'_6 orbit_6 incidence_6 combination'_6" by code_simp
  show "difference_certificate 6 inverse_6 8 orbit_6 orbit'_6 incidence_6 functional_6 (4, 7)" by code_simp
qed

definition gram_7 :: "int list list" where
  "gram_7 =
    [[3, 0, 0, 1, 0, 0, 0], [0, 3, 0, 0, 1, 0, 0], [0, 0, 3, 0, 0, 1, 0], [1, 0, 0, 3, 0, 0, 1], [0, 1, 0, 0, 3, 0, 0], [0, 0,
    1, 0, 0, 3, 0], [0, 0, 0, 1, 0, 0, 3]]"

definition inverse_7 :: "int list list" where
  "inverse_7 =
    [[64, 0, 0, (-24), 0, 0, 8], [0, 63, 0, 0, (-21), 0, 0], [0, 0, 63, 0, 0, (-21), 0], [(-24), 0, 0, 72, 0, 0, (-24)], [0,
    (-21), 0, 0, 63, 0, 0], [0, 0, (-21), 0, 0, 63, 0], [8, 0, 0, (-24), 0, 0, 64]]"

definition first_7 :: "int list list" where
  "first_7 =
    [[0, 0, 0, 0, 0, 0, 8], [8, 0, 0, 0, 0, 0, (-1)], [0, 8, 0, 0, 0, 0, 0], [0, 0, 8, 0, 0, 0, (-3)], [0, 0, 0, 8, 0, 0, 3],
    [0, 0, 0, 0, 8, 0, 0], [0, 0, 0, 0, 0, 8, 1]]"

definition second_7 :: "int list list" where
  "second_7 =
    [[0, 0, 0, 0, 0, 0, 8], [8, 0, 0, 0, 0, 0, (-1)], [0, (-8), 0, 0, 0, 0, 0], [0, 0, 8, 0, 0, 0, (-3)], [0, 0, 0, 8, 0, 0,
    3], [0, 0, 0, 0, (-8), 0, 0], [0, 0, 0, 0, 0, 8, 1]]"

definition orbit_7 :: "int list list" where
  "orbit_7 =
    [[1, 0, 0, 0, 0, 0, 0], [0, 8, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0], [0, 0, 0, 512, 0, 0, 0], [0, 0, 0, 0, 4096, 0, 0],
    [0, 0, 0, 0, 0, 32768, 0], [0, 0, 0, 0, 0, 0, 262144], [2097152, (-262144), 0, (-786432), 786432, 0, 262144], [2097152,
    16515072, (-2097152), (-786432), (-5505024), 6291456, 262144], [2097152, 16515072, 132120576, (-17563648), (-5505024),
    (-44040192), 50593792]]"

definition orbit'_7 :: "int list list" where
  "orbit'_7 =
    [[1, 0, 0, 0, 0, 0, 0], [0, 8, 0, 0, 0, 0, 0], [0, 0, (-64), 0, 0, 0, 0], [0, 0, 0, (-512), 0, 0, 0], [0, 0, 0, 0, (-4096),
    0, 0], [0, 0, 0, 0, 0, 32768, 0], [0, 0, 0, 0, 0, 0, 262144], [2097152, (-262144), 0, (-786432), 786432, 0, 262144],
    [2097152, 16515072, 2097152, (-786432), (-5505024), (-6291456), 262144], [2097152, 16515072, (-132120576), 15990784,
    (-5505024), 44040192, (-50069504)]]"

definition incidence_7 :: "bool list" where
  "incidence_7 =
    [True, False, False, True, False, False, False, True, True, True]"

definition combination_7 :: "(int \<times> (nat \<times> int) list) list" where
  "combination_7 =
    [(1, [(0, 1)]), (1, [(1, 1)]), (1, [(2, (-1))]), (1, [(3, (-1))]), (1, [(4, (-1))]), (1, [(5, 1)]), (1, [(6, 1)]), (1, [(7,
    1)]), (1, [(8, 1), (2, 65536), (5, (-384))])]"

definition combination'_7 :: "(int \<times> (nat \<times> int) list) list" where
  "combination'_7 =
    [(1, [(0, 1)]), (1, [(1, 1)]), (1, [(2, (-1))]), (1, [(3, (-1))]), (1, [(4, (-1))]), (1, [(5, 1)]), (1, [(6, 1)]), (1, [(7,
    1)]), (1, [(8, 1), (2, 65536), (5, 384)])]"

definition functional_7 :: "(nat \<times> nat \<times> int) list" where
  "functional_7 =
    [(5, 6, 3), (4, 3, (-8)), (5, 3, 1), (4, 6, (-24))]"

theorem pair_dimension_7: "\<exists>(A :: bool \<Rightarrow> complex ^ 7 ^ 7) (B :: bool \<Rightarrow> complex ^ 7 ^ 7). channel A \<and> unital A \<and> channel B \<and> unital B \<and>
    (\<forall>k<10. power_system A k = power_system B k) \<and> power_system A 10 \<noteq> power_system B 10"
proof (rule certified_pair)
  show "CARD(7) = 7" by simp
  show "gram_certificate 7 3 gram_7 168 inverse_7" by code_simp
  show "orbit_certificate 7 gram_7 8 first_7 10 orbit_7 incidence_7" by code_simp
  show "orbit_certificate 7 gram_7 8 second_7 10 orbit'_7 incidence_7" by code_simp
  show "combination_certificate 7 10 orbit_7 orbit'_7 incidence_7 combination_7" by code_simp
  show "combination_certificate 7 10 orbit'_7 orbit_7 incidence_7 combination'_7" by code_simp
  show "difference_certificate 7 inverse_7 10 orbit_7 orbit'_7 incidence_7 functional_7 (9, 3)" by code_simp
qed

definition gram_8 :: "int list list" where
  "gram_8 =
    [[3, 0, 0, 1, 0, 0, 0, 0], [0, 3, 0, 0, 1, 0, 0, 0], [0, 0, 3, 0, 0, 1, 0, 0], [1, 0, 0, 3, 0, 0, 1, 0], [0, 1, 0, 0, 3, 0,
    0, 1], [0, 0, 1, 0, 0, 3, 0, 0], [0, 0, 0, 1, 0, 0, 3, 0], [0, 0, 0, 0, 1, 0, 0, 3]]"

definition inverse_8 :: "int list list" where
  "inverse_8 =
    [[64, 0, 0, (-24), 0, 0, 8, 0], [0, 64, 0, 0, (-24), 0, 0, 8], [0, 0, 63, 0, 0, (-21), 0, 0], [(-24), 0, 0, 72, 0, 0,
    (-24), 0], [0, (-24), 0, 0, 72, 0, 0, (-24)], [0, 0, (-21), 0, 0, 63, 0, 0], [8, 0, 0, (-24), 0, 0, 64, 0], [0, 8, 0, 0,
    (-24), 0, 0, 64]]"

definition first_8 :: "int list list" where
  "first_8 =
    [[0, 0, 0, 0, 0, 0, 0, 8], [8, 0, 0, 0, 0, 0, 0, 0], [0, 8, 0, 0, 0, 0, 0, (-1)], [0, 0, 8, 0, 0, 0, 0, (-3)], [0, 0, 0, 8,
    0, 0, 0, 0], [0, 0, 0, 0, 8, 0, 0, 3], [0, 0, 0, 0, 0, 8, 0, 1], [0, 0, 0, 0, 0, 0, 8, 0]]"

definition second_8 :: "int list list" where
  "second_8 =
    [[0, 0, 0, 0, 0, 0, 0, (-8)], [8, 0, 0, 0, 0, 0, 0, 0], [0, 8, 0, 0, 0, 0, 0, (-1)], [0, 0, 8, 0, 0, 0, 0, 3], [0, 0, 0, 8,
    0, 0, 0, 0], [0, 0, 0, 0, 8, 0, 0, 3], [0, 0, 0, 0, 0, 8, 0, (-1)], [0, 0, 0, 0, 0, 0, 8, 0]]"

definition orbit_8 :: "int list list" where
  "orbit_8 =
    [[1, 0, 0, 0, 0, 0, 0, 0], [0, 8, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0], [0, 0, 0, 512, 0, 0, 0, 0], [0, 0, 0, 0,
    4096, 0, 0, 0], [0, 0, 0, 0, 0, 32768, 0, 0], [0, 0, 0, 0, 0, 0, 262144, 0], [0, 0, 0, 0, 0, 0, 0, 2097152], [16777216, 0,
    (-2097152), (-6291456), 0, 6291456, 2097152, 0], [0, 134217728, 0, (-16777216), (-50331648), 0, 50331648, 16777216],
    [134217728, 0, 1056964608, (-50331648), (-134217728), (-352321536), 16777216, 402653184]]"

definition orbit'_8 :: "int list list" where
  "orbit'_8 =
    [[1, 0, 0, 0, 0, 0, 0, 0], [0, 8, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0], [0, 0, 0, 512, 0, 0, 0, 0], [0, 0, 0, 0,
    4096, 0, 0, 0], [0, 0, 0, 0, 0, 32768, 0, 0], [0, 0, 0, 0, 0, 0, 262144, 0], [0, 0, 0, 0, 0, 0, 0, 2097152], [(-16777216),
    0, (-2097152), 6291456, 0, 6291456, (-2097152), 0], [0, (-134217728), 0, (-16777216), 50331648, 0, 50331648, (-16777216)],
    [134217728, 0, (-1056964608), (-50331648), (-134217728), 352321536, 16777216, 402653184]]"

definition incidence_8 :: "bool list" where
  "incidence_8 =
    [True, False, False, True, False, False, False, False, True, True, True]"

definition combination_8 :: "(int \<times> (nat \<times> int) list) list" where
  "combination_8 =
    [(1, [(0, 1)]), (1, [(1, 1)]), (1, [(2, 1)]), (1, [(3, 1)]), (1, [(4, 1)]), (1, [(5, 1)]), (1, [(6, 1)]), (1, [(7, 1)]),
    (1, [(8, (-1)), (2, (-65536)), (5, 384)]), (1, [(9, (-1)), (3, (-65536)), (6, 384)])]"

definition combination'_8 :: "(int \<times> (nat \<times> int) list) list" where
  "combination'_8 =
    [(1, [(0, 1)]), (1, [(1, 1)]), (1, [(2, 1)]), (1, [(3, 1)]), (1, [(4, 1)]), (1, [(5, 1)]), (1, [(6, 1)]), (1, [(7, 1)]),
    (1, [(8, (-1)), (2, (-65536)), (5, 384)]), (1, [(9, (-1)), (3, (-65536)), (6, 384)])]"

definition functional_8 :: "(nat \<times> nat \<times> int) list" where
  "functional_8 =
    [(5, 7, 3), (3, 4, (-7)), (3, 7, (-21)), (5, 4, 1)]"

theorem pair_dimension_8: "\<exists>(A :: bool \<Rightarrow> complex ^ 8 ^ 8) (B :: bool \<Rightarrow> complex ^ 8 ^ 8). channel A \<and> unital A \<and> channel B \<and> unital B \<and>
    (\<forall>k<11. power_system A k = power_system B k) \<and> power_system A 11 \<noteq> power_system B 11"
proof (rule certified_pair)
  show "CARD(8) = 8" by simp
  show "gram_certificate 8 3 gram_8 168 inverse_8" by code_simp
  show "orbit_certificate 8 gram_8 8 first_8 11 orbit_8 incidence_8" by code_simp
  show "orbit_certificate 8 gram_8 8 second_8 11 orbit'_8 incidence_8" by code_simp
  show "combination_certificate 8 11 orbit_8 orbit'_8 incidence_8 combination_8" by code_simp
  show "combination_certificate 8 11 orbit'_8 orbit_8 incidence_8 combination'_8" by code_simp
  show "difference_certificate 8 inverse_8 11 orbit_8 orbit'_8 incidence_8 functional_8 (10, 4)" by code_simp
qed

definition gram_9 :: "int list list" where
  "gram_9 =
    [[3, 0, 0, 0, 1, 0, 0, 0, 0], [0, 3, 0, 0, 0, 1, 0, 0, 0], [0, 0, 3, 0, 0, 0, 1, 0, 0], [0, 0, 0, 3, 0, 0, 0, 1, 0], [1, 0,
    0, 0, 3, 0, 0, 0, 1], [0, 1, 0, 0, 0, 3, 0, 0, 0], [0, 0, 1, 0, 0, 0, 3, 0, 0], [0, 0, 0, 1, 0, 0, 0, 3, 0], [0, 0, 0, 0,
    1, 0, 0, 0, 3]]"

definition inverse_9 :: "int list list" where
  "inverse_9 =
    [[64, 0, 0, 0, (-24), 0, 0, 0, 8], [0, 63, 0, 0, 0, (-21), 0, 0, 0], [0, 0, 63, 0, 0, 0, (-21), 0, 0], [0, 0, 0, 63, 0, 0,
    0, (-21), 0], [(-24), 0, 0, 0, 72, 0, 0, 0, (-24)], [0, (-21), 0, 0, 0, 63, 0, 0, 0], [0, 0, (-21), 0, 0, 0, 63, 0, 0], [0,
    0, 0, (-21), 0, 0, 0, 63, 0], [8, 0, 0, 0, (-24), 0, 0, 0, 64]]"

definition first_9 :: "int list list" where
  "first_9 =
    [[0, 0, 0, 0, 0, 0, 0, 0, 8], [8, 0, 0, 0, 0, 0, 0, 0, (-1)], [0, 8, 0, 0, 0, 0, 0, 0, 0], [0, 0, 8, 0, 0, 0, 0, 0, 0], [0,
    0, 0, 8, 0, 0, 0, 0, (-3)], [0, 0, 0, 0, 8, 0, 0, 0, 3], [0, 0, 0, 0, 0, 8, 0, 0, 0], [0, 0, 0, 0, 0, 0, 8, 0, 0], [0, 0,
    0, 0, 0, 0, 0, 8, 1]]"

definition second_9 :: "int list list" where
  "second_9 =
    [[0, 0, 0, 0, 0, 0, 0, 0, 8], [8, 0, 0, 0, 0, 0, 0, 0, (-1)], [0, 8, 0, 0, 0, 0, 0, 0, 0], [0, 0, (-8), 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 8, 0, 0, 0, 0, (-3)], [0, 0, 0, 0, 8, 0, 0, 0, 3], [0, 0, 0, 0, 0, 8, 0, 0, 0], [0, 0, 0, 0, 0, 0, (-8), 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 8, 1]]"

definition orbit_9 :: "int list list" where
  "orbit_9 =
    [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 8, 0, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0], [0, 0, 0, 512, 0, 0, 0, 0, 0], [0,
    0, 0, 0, 4096, 0, 0, 0, 0], [0, 0, 0, 0, 0, 32768, 0, 0, 0], [0, 0, 0, 0, 0, 0, 262144, 0, 0], [0, 0, 0, 0, 0, 0, 0,
    2097152, 0], [0, 0, 0, 0, 0, 0, 0, 0, 16777216], [134217728, (-16777216), 0, 0, (-50331648), 50331648, 0, 0, 16777216],
    [134217728, 1056964608, (-134217728), 0, (-50331648), (-352321536), 402653184, 0, 16777216], [134217728, 1056964608,
    8455716864, (-1073741824), (-50331648), (-352321536), (-2818572288), 3221225472, 16777216], [134217728, 1056964608,
    8455716864, 67645734912, (-8640266240), (-352321536), (-2818572288), (-22548578304), 25786580992]]"

definition orbit'_9 :: "int list list" where
  "orbit'_9 =
    [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 8, 0, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0], [0, 0, 0, (-512), 0, 0, 0, 0, 0],
    [0, 0, 0, 0, (-4096), 0, 0, 0, 0], [0, 0, 0, 0, 0, (-32768), 0, 0, 0], [0, 0, 0, 0, 0, 0, (-262144), 0, 0], [0, 0, 0, 0, 0,
    0, 0, 2097152, 0], [0, 0, 0, 0, 0, 0, 0, 0, 16777216], [134217728, (-16777216), 0, 0, (-50331648), 50331648, 0, 0,
    16777216], [134217728, 1056964608, (-134217728), 0, (-50331648), (-352321536), 402653184, 0, 16777216], [134217728,
    1056964608, 8455716864, 1073741824, (-50331648), (-352321536), (-2818572288), (-3221225472), 16777216], [134217728,
    1056964608, 8455716864, (-67645734912), 8539602944, (-352321536), (-2818572288), 22548578304, (-25753026560)]]"

definition incidence_9 :: "bool list" where
  "incidence_9 =
    [True, False, False, False, True, False, False, False, False, True, True, True, True]"

definition combination_9 :: "(int \<times> (nat \<times> int) list) list" where
  "combination_9 =
    [(1, [(0, 1)]), (1, [(1, 1)]), (1, [(2, 1)]), (1, [(3, (-1))]), (1, [(4, (-1))]), (1, [(5, (-1))]), (1, [(6, (-1))]), (1,
    [(7, 1)]), (1, [(8, 1)]), (1, [(9, 1)]), (1, [(10, 1)]), (1, [(11, 1), (3, 4194304), (7, (-3072))])]"

definition combination'_9 :: "(int \<times> (nat \<times> int) list) list" where
  "combination'_9 =
    [(1, [(0, 1)]), (1, [(1, 1)]), (1, [(2, 1)]), (1, [(3, (-1))]), (1, [(4, (-1))]), (1, [(5, (-1))]), (1, [(6, (-1))]), (1,
    [(7, 1)]), (1, [(8, 1)]), (1, [(9, 1)]), (1, [(10, 1)]), (1, [(11, 1), (3, 4194304), (7, 3072)])]"

definition functional_9 :: "(nat \<times> nat \<times> int) list" where
  "functional_9 =
    [(5, 7, 1), (4, 6, 56), (4, 7, (-7)), (5, 6, (-8))]"

theorem pair_dimension_9: "\<exists>(A :: bool \<Rightarrow> complex ^ 9 ^ 9) (B :: bool \<Rightarrow> complex ^ 9 ^ 9). channel A \<and> unital A \<and> channel B \<and> unital B \<and>
    (\<forall>k<13. power_system A k = power_system B k) \<and> power_system A 13 \<noteq> power_system B 13"
proof (rule certified_pair)
  show "CARD(9) = 9" by simp
  show "gram_certificate 9 3 gram_9 168 inverse_9" by code_simp
  show "orbit_certificate 9 gram_9 8 first_9 13 orbit_9 incidence_9" by code_simp
  show "orbit_certificate 9 gram_9 8 second_9 13 orbit'_9 incidence_9" by code_simp
  show "combination_certificate 9 13 orbit_9 orbit'_9 incidence_9 combination_9" by code_simp
  show "combination_certificate 9 13 orbit'_9 orbit_9 incidence_9 combination'_9" by code_simp
  show "difference_certificate 9 inverse_9 13 orbit_9 orbit'_9 incidence_9 functional_9 (4, 12)" by code_simp
qed

end
