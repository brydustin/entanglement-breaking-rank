theory Vanishing_Triple_L
  imports Triple_Sums
begin

section \<open>All numbers $L_i$ are zero\<close>

lemma tri_phase_norm:
  assumes "plane_data V e s n" "i \<noteq> j" "j \<noteq> k" "k \<noteq> i"
  shows "cmod (tri_phase e i j k) = 1"
  by (simp add: tri_phase_def norm_mult plane_dataD(1)[OF assms(1,2)] plane_dataD(1)[OF assms(1,3)] plane_dataD(1)[OF assms(1,4)])

lemma Re_sum_phase:
  assumes "(\<Sum>k\<in>K. cnj (\<psi> k) * of_real (x k)) = of_real c"
  shows "(\<Sum>k\<in>K. Re (\<psi> k) * x k) = c"
  using arg_cong[OF assms, of Re] by (simp add: Re_sum)

lemma Re_sum_phase_square:
  assumes "(\<Sum>k\<in>K. (cnj (\<psi> k))\<^sup>2 * of_real (x k)) = of_real c" and "(\<Sum>k\<in>K. x k) = b" and "\<And>k. k \<in> K \<Longrightarrow> cmod (\<psi> k) = 1"
  shows "(\<Sum>k\<in>K. (Re (\<psi> k))\<^sup>2 * x k) = (b + c) / 2"
proof -
  have "Re ((cnj (\<psi> k))\<^sup>2 * of_real (x k)) = 2 * ((Re (\<psi> k))\<^sup>2 * x k) - x k" if "k \<in> K" for k
  proof -
    have "(Re (\<psi> k))\<^sup>2 + (Im (\<psi> k))\<^sup>2 = 1" using assms(3)[OF that] by (simp add: cmod_power2[symmetric])
    hence E: "Re ((cnj (\<psi> k))\<^sup>2) = 2 * (Re (\<psi> k))\<^sup>2 - 1" by (simp add: power2_eq_square)
    have "Re (z * of_real y) = Re z * y" for z y by simp
    thus ?thesis unfolding E by (simp only: left_diff_distrib mult_1_left mult.assoc E)
  qed
  hence "(\<Sum>k\<in>K. Re ((cnj (\<psi> k))\<^sup>2 * of_real (x k))) = 2 * (\<Sum>k\<in>K. (Re (\<psi> k))\<^sup>2 * x k) - b"
    unfolding assms(2)[symmetric] sum_distrib_left sum_subtractf[symmetric] by (rule sum.cong[OF refl])
  moreover have "(\<Sum>k\<in>K. Re ((cnj (\<psi> k))\<^sup>2 * of_real (x k))) = c"
    using arg_cong[OF assms(1), of Re] by (simp only: Re_sum Re_complex_of_real)
  ultimately show ?thesis by simp
qed

theorem triple_sums:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "plane_frame V" and D: "plane_data V e s n" and d: "CARD('d) = 4" and ij: "i \<noteq> j"
  defines "\<kappa> \<equiv> \<lambda>k. Re (tri_phase e i j k)" and "K \<equiv> UNIV - {i, j}" and "r \<equiv> s i j"
    and "s1 \<equiv> \<lambda>k. s j k" and "s2 \<equiv> \<lambda>k. s k i"
    and "m1 \<equiv> \<lambda>k. tri_m s n i j k" and "m2 \<equiv> \<lambda>k. tri_m s n j k i" and "m3 \<equiv> \<lambda>k. tri_m s n k i j"
  shows "(\<Sum>k\<in>K. s2 k * m1 k) = - 4 * r" and "(\<Sum>k\<in>K. s1 k * m2 k) = - 4 * r"
    and "(\<Sum>k\<in>K. \<kappa> k * m3 k) = 6 * r" and "(\<Sum>k\<in>K. \<kappa> k * (s2 k * s1 k)) = 0"
    and "(\<Sum>k\<in>K. \<kappa> k * (m1 k * m2 k)) = 0"
    and "(\<Sum>k\<in>K. \<kappa> k * (s2 k * m2 k)) = 3 + r\<^sup>2" and "(\<Sum>k\<in>K. \<kappa> k * (m1 k * s1 k)) = 3 + r\<^sup>2"
    and "(\<Sum>k\<in>K. (\<kappa> k)\<^sup>2 * (s2 k * s2 k)) = 3 + r\<^sup>2" and "(\<Sum>k\<in>K. (\<kappa> k)\<^sup>2 * (s2 k * m1 k)) = 0"
    and "(\<Sum>k\<in>K. (\<kappa> k)\<^sup>2 * (m1 k * m1 k)) = 3 + r\<^sup>2"
    and "(\<Sum>k\<in>K. \<kappa> k * (s2 k * s2 k * m3 k)) = 3 * r + r ^ 3" and "(\<Sum>k\<in>K. \<kappa> k * (s2 k * m1 k * m3 k)) = 0"
    and "(\<Sum>k\<in>K. s2 k * s2 k) = 9 - r\<^sup>2"
proof -
  note C = triple_sums_complex[OF F D d ij, folded K_def r_def]
  have u: "cmod (tri_phase e i j k) = 1" if "k \<in> K" for k
    by (rule tri_phase_norm[OF D ij]) (use that in \<open>auto simp: K_def\<close>)
  have R: "(\<Sum>k\<in>K. x k) = c" if "(\<Sum>k\<in>K. complex_of_real (x k)) = of_real c" for x c
    using that unfolding of_real_sum[symmetric] of_real_eq_iff .
  show a1: "(\<Sum>k\<in>K. s2 k * m1 k) = - 4 * r" by (rule R) (simp add: s2_def m1_def C(2))
  show a0: "(\<Sum>k\<in>K. s2 k * s2 k) = 9 - r\<^sup>2" by (rule R) (simp add: s2_def C(1))
  have a2: "(\<Sum>k\<in>K. m1 k * m1 k) = 5 + 3 * r\<^sup>2" by (rule R) (simp add: m1_def C(3))
  show "(\<Sum>k\<in>K. \<kappa> k * m3 k) = 6 * r" unfolding \<kappa>_def m3_def by (rule Re_sum_phase) (simp add: C(4))
  show "(\<Sum>k\<in>K. \<kappa> k * (s2 k * s1 k)) = 0" unfolding \<kappa>_def s1_def s2_def by (rule Re_sum_phase) (simp add: C(5))
  show "(\<Sum>k\<in>K. \<kappa> k * (m1 k * m2 k)) = 0" unfolding \<kappa>_def m1_def m2_def by (rule Re_sum_phase) (simp add: C(6))
  show "(\<Sum>k\<in>K. \<kappa> k * (s2 k * m2 k)) = 3 + r\<^sup>2" unfolding \<kappa>_def s2_def m2_def by (rule Re_sum_phase) (simp add: C(7))
  show "(\<Sum>k\<in>K. \<kappa> k * (m1 k * s1 k)) = 3 + r\<^sup>2" unfolding \<kappa>_def s1_def m1_def by (rule Re_sum_phase) (simp add: C(8))
  have "(\<Sum>k\<in>K. (\<kappa> k)\<^sup>2 * (s2 k * s2 k)) = (9 - r\<^sup>2 + (3 * r\<^sup>2 - 3)) / 2"
    unfolding \<kappa>_def by (rule Re_sum_phase_square[OF _ a0 u]) (simp_all add: s2_def C(9))
  thus "(\<Sum>k\<in>K. (\<kappa> k)\<^sup>2 * (s2 k * s2 k)) = 3 + r\<^sup>2" by simp
  have "(\<Sum>k\<in>K. (\<kappa> k)\<^sup>2 * (s2 k * m1 k)) = (- 4 * r + 4 * r) / 2"
    unfolding \<kappa>_def by (rule Re_sum_phase_square[OF _ a1 u]) (simp_all add: s2_def m1_def C(10))
  thus "(\<Sum>k\<in>K. (\<kappa> k)\<^sup>2 * (s2 k * m1 k)) = 0" by simp
  have "(\<Sum>k\<in>K. (\<kappa> k)\<^sup>2 * (m1 k * m1 k)) = (5 + 3 * r\<^sup>2 + (1 - r\<^sup>2)) / 2"
    unfolding \<kappa>_def by (rule Re_sum_phase_square[OF _ a2 u]) (simp_all add: m1_def C(11))
  thus "(\<Sum>k\<in>K. (\<kappa> k)\<^sup>2 * (m1 k * m1 k)) = 3 + r\<^sup>2" by simp
  show "(\<Sum>k\<in>K. \<kappa> k * (s2 k * s2 k * m3 k)) = 3 * r + r ^ 3" unfolding \<kappa>_def s2_def m3_def by (rule Re_sum_phase) (simp add: C(12))
  show "(\<Sum>k\<in>K. \<kappa> k * (s2 k * m1 k * m3 k)) = 0" unfolding \<kappa>_def s2_def m1_def m3_def by (rule Re_sum_phase) (simp add: C(13))
  show "(\<Sum>k\<in>K. s1 k * m2 k) = - 4 * r"
  proof (rule R)
    have K': "UNIV - {j, i} = K" by (auto simp: K_def)
    have "complex_of_real (s1 k * m2 k) = of_real (s k j) * of_real (tri_m s n j i k)" if "k \<in> K" for k
    proof -
      from that have k: "j \<noteq> k" by (auto simp: K_def)
      have "tri_m s n j i k = tri_m s n j k i"
        unfolding tri_m_def plane_dataD(3,4)[OF D k] plane_dataD(3,4)[OF D ij] by (rule triple_m_commute)
      thus ?thesis unfolding s1_def m2_def plane_dataD(3)[OF D k] by simp
    qed
    hence "(\<Sum>k\<in>K. complex_of_real (s1 k * m2 k)) = (\<Sum>k\<in>K. of_real (s k j) * of_real (tri_m s n j i k))" by (rule sum.cong[OF refl])
    also have "\<dots> = - 4 * of_real (s j i)" by (rule triple_sums_complex(2)[OF F D d ij[symmetric], unfolded K'])
    finally show "(\<Sum>k\<in>K. complex_of_real (s1 k * m2 k)) = of_real (- 4 * r)"
      unfolding plane_dataD(3)[OF D ij] r_def by simp
  qed
qed

lemma card_minus_two:
  fixes i j :: "'k::finite"
  assumes "i \<noteq> j"
  shows "real (card (UNIV - {i, j})) = real CARD('k) - 2"
proof -
  have "card {i, j} \<le> CARD('k)" by (rule card_mono) auto
  thus ?thesis using assms by (simp add: card_Diff_subset of_nat_diff)
qed

corollary sums_with_L:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "plane_frame V" and D: "plane_data V e s n" and d: "CARD('d) = 4" and k16: "CARD('k) = 16" and ij: "i \<noteq> j"
  shows "(\<Sum>k\<in>UNIV - {i, j}. tri_L e s n k i j) = 0"
    and "(\<Sum>k\<in>UNIV - {i, j}. Re (tri_phase e i j k) * s k i * tri_L e s n i j k) = 0"
    and "(\<Sum>k\<in>UNIV - {i, j}. Re (tri_phase e i j k) * tri_m s n i j k * tri_L e s n i j k) = 0"
proof -
  let ?K = "UNIV - {i, j}" and ?\<kappa> = "\<lambda>k. Re (tri_phase e i j k)" and ?r = "s i j"
  let ?s1 = "\<lambda>k. s j k" and ?s2 = "\<lambda>k. s k i" and ?m1 = "\<lambda>k. tri_m s n i j k" and ?m2 = "\<lambda>k. tri_m s n j k i" and ?m3 = "\<lambda>k. tri_m s n k i j"
  note T = triple_sums[OF F D d ij]
  have p: "tri_phase e k i j = tri_phase e i j k" for k by (simp add: tri_phase_def mult_ac)
  have L3: "tri_L e s n k i j = ?r - ?\<kappa> k * ?m3 k + ?s1 k * ?m2 k + ?s2 k * ?m1 k - 2 * (?\<kappa> k * (?s2 k * ?s1 k))" for k
    unfolding tri_L_def triple_L_def p by (simp add: algebra_simps)
  have L1: "tri_L e s n i j k = ?s1 k - ?\<kappa> k * ?m1 k + ?s2 k * ?m3 k + ?r * ?m2 k - 2 * ?\<kappa> k * ?s2 k * ?r" for k
    unfolding tri_L_def triple_L_def by (simp add: algebra_simps)
  have "(\<Sum>k\<in>?K. tri_L e s n k i j) = real (card ?K) * ?r - (\<Sum>k\<in>?K. ?\<kappa> k * ?m3 k) + (\<Sum>k\<in>?K. ?s1 k * ?m2 k)
      + (\<Sum>k\<in>?K. ?s2 k * ?m1 k) - 2 * (\<Sum>k\<in>?K. ?\<kappa> k * (?s2 k * ?s1 k))"
    unfolding L3 sum_distrib_left sum.distrib sum_subtractf by simp
  thus "(\<Sum>k\<in>?K. tri_L e s n k i j) = 0"
    unfolding T card_minus_two[OF ij] k16 by simp
  have "(\<Sum>k\<in>?K. ?\<kappa> k * ?s2 k * tri_L e s n i j k) = (\<Sum>k\<in>?K. ?\<kappa> k * (?s2 k * ?s1 k)) - (\<Sum>k\<in>?K. (?\<kappa> k)\<^sup>2 * (?s2 k * ?m1 k))
      + (\<Sum>k\<in>?K. ?\<kappa> k * (?s2 k * ?s2 k * ?m3 k)) + ?r * (\<Sum>k\<in>?K. ?\<kappa> k * (?s2 k * ?m2 k)) - 2 * ?r * (\<Sum>k\<in>?K. (?\<kappa> k)\<^sup>2 * (?s2 k * ?s2 k))"
    unfolding L1 sum_distrib_left sum.distrib[symmetric] sum_subtractf[symmetric] by (rule sum.cong[OF refl]) algebra
  thus "(\<Sum>k\<in>?K. ?\<kappa> k * ?s2 k * tri_L e s n i j k) = 0"
    unfolding T by (simp add: algebra_simps power2_eq_square power3_eq_cube)
  have "(\<Sum>k\<in>?K. ?\<kappa> k * ?m1 k * tri_L e s n i j k) = (\<Sum>k\<in>?K. ?\<kappa> k * (?m1 k * ?s1 k)) - (\<Sum>k\<in>?K. (?\<kappa> k)\<^sup>2 * (?m1 k * ?m1 k))
      + (\<Sum>k\<in>?K. ?\<kappa> k * (?s2 k * ?m1 k * ?m3 k)) + ?r * (\<Sum>k\<in>?K. ?\<kappa> k * (?m1 k * ?m2 k)) - 2 * ?r * (\<Sum>k\<in>?K. (?\<kappa> k)\<^sup>2 * (?s2 k * ?m1 k))"
    unfolding L1 sum_distrib_left sum.distrib[symmetric] sum_subtractf[symmetric] by (rule sum.cong[OF refl]) algebra
  thus "(\<Sum>k\<in>?K. ?\<kappa> k * ?m1 k * tri_L e s n i j k) = 0"
    unfolding T by simp
qed

subsection \<open>Sums over ordered triples\<close>

definition triple_sum :: "('k::finite \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> real) \<Rightarrow> real" where
  "triple_sum G = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. if i \<noteq> j \<and> j \<noteq> k \<and> k \<noteq> i then G i j k else 0)"

lemma triple_sum_rotate: "triple_sum (\<lambda>i j k. G j k i) = triple_sum G"
proof -
  have "triple_sum (\<lambda>i j k. G j k i) = (\<Sum>j\<in>UNIV. \<Sum>i\<in>UNIV. \<Sum>k\<in>UNIV. if i \<noteq> j \<and> j \<noteq> k \<and> k \<noteq> i then G j k i else 0)"
    unfolding triple_sum_def by (rule sum.swap)
  also have "\<dots> = (\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. \<Sum>i\<in>UNIV. if i \<noteq> j \<and> j \<noteq> k \<and> k \<noteq> i then G j k i else 0)"
    by (rule sum.cong[OF refl]) (rule sum.swap)
  also have "\<dots> = triple_sum G"
    unfolding triple_sum_def by (intro sum.cong refl if_cong) auto
  finally show ?thesis .
qed

lemma triple_sum_add: "triple_sum (\<lambda>i j k. G i j k + H i j k) = triple_sum G + triple_sum H"
  unfolding triple_sum_def sum.distrib[symmetric] by (intro sum.cong refl) simp

lemma triple_sum_zero:
  fixes G :: "'k::finite \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> real"
  assumes "\<And>i j. i \<noteq> j \<Longrightarrow> (\<Sum>k\<in>UNIV - {i, j}. G i j k) = 0"
  shows "triple_sum G = 0"
  unfolding triple_sum_def
proof (rule sum.neutral, rule ballI, rule sum.neutral, rule ballI)
  fix i j :: 'k
  show "(\<Sum>k\<in>UNIV. if i \<noteq> j \<and> j \<noteq> k \<and> k \<noteq> i then G i j k else 0) = 0"
  proof (cases "i = j")
    case False
    have "(\<Sum>k\<in>UNIV. if i \<noteq> j \<and> j \<noteq> k \<and> k \<noteq> i then G i j k else 0) = (\<Sum>k\<in>UNIV - {i, j}. G i j k)"
      by (rule sum.mono_neutral_cong_right) (use False in auto)
    thus ?thesis using assms[OF False] by simp
  qed simp
qed

theorem triple_L_zero:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "plane_frame V" and D: "plane_data V e s n" and d: "CARD('d) = 4" and k16: "CARD('k) = 16"
    and ij: "i \<noteq> j" and jk: "j \<noteq> k" and ki: "k \<noteq> i"
  shows "tri_L e s n i j k = 0"
proof -
  let ?L = "tri_L e s n" and ?\<kappa> = "\<lambda>i j k. Re (tri_phase e i j k)" and ?m = "tri_m s n"
  define A where "A i j k = (s i j)^3 * ?L k i j" for i j k
  define B where "B i j k = ?\<kappa> i j k * ?m i j k * ?L i j k" for i j k
  define C where "C i j k = 2 * s i j * (?\<kappa> i j k * s k i * ?L i j k)" for i j k
  have A0: "triple_sum A = 0"
    by (rule triple_sum_zero) (simp only: A_def sum_distrib_left[symmetric] sums_with_L(1)[OF F D d k16] mult_zero_right simp_thms)
  have B0: "triple_sum B = 0"
    by (rule triple_sum_zero) (simp only: B_def sums_with_L(3)[OF F D d k16] simp_thms)
  have C0: "triple_sum C = 0"
    by (rule triple_sum_zero) (simp only: C_def sum_distrib_left[symmetric] sums_with_L(2)[OF F D d k16] mult_zero_right simp_thms)
  have rot: "triple_sum (\<lambda>i j k. G j k i) = 0" "triple_sum (\<lambda>i j k. G k i j) = 0" if "triple_sum G = 0" for G :: "'k \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> real"
    using that triple_sum_rotate[of G] triple_sum_rotate[of "\<lambda>i j k. G j k i"] by simp_all
  define Q where "Q i j k = (?L i j k)\<^sup>2 + (?L j k i)\<^sup>2 + (?L k i j)\<^sup>2" for i j k
  define R where "R i j k = (A j k i + (A k i j + A i j k)) + ((B i j k + (B j k i + B k i j)) + (C i j k + (C j k i + C k i j)))" for i j k
  have R0: "triple_sum R = 0"
    unfolding R_def triple_sum_add using A0 B0 C0 rot[OF A0] rot[OF B0] rot[OF C0] by simp
  have QR: "Q i j k + R i j k = 0" if h: "i \<noteq> j" "j \<noteq> k" "k \<noteq> i" for i j k
  proof -
    note TL = triple_lemma[OF D plane_frameD(1)[OF F] d h]
    have p: "tri_phase e j k i = tri_phase e i j k" "tri_phase e k i j = tri_phase e i j k" by (simp_all add: tri_phase_def mult_ac)
    have nn: "3 * (n a b \<bullet> n a b) = 1 + (s a b)\<^sup>2 / 3" if "a \<noteq> b" for a b
      unfolding plane_dataD(5)[OF D that] by simp
    have m: "3 * (n j k \<bullet> n k i) = ?m k i j + s j k * s k i / 3" "3 * (n k i \<bullet> n i j) = ?m i j k + s k i * s i j / 3"
      "3 * (n i j \<bullet> n j k) = ?m j k i + s i j * s j k / 3"
      by (simp_all add: tri_m_def triple_m_def)
    have L: "?L i j k = triple_L (?\<kappa> i j k) (s j k) (s k i) (s i j) (?m i j k) (?m j k i) (?m k i j)"
      "?L j k i = triple_L (?\<kappa> i j k) (s k i) (s i j) (s j k) (?m j k i) (?m k i j) (?m i j k)"
      "?L k i j = triple_L (?\<kappa> i j k) (s i j) (s j k) (s k i) (?m k i j) (?m i j k) (?m j k i)"
      unfolding tri_L_def p by simp_all
    have "(?L i j k)\<^sup>2 + (?L j k i)\<^sup>2 + (?L k i j)\<^sup>2 + ((s j k)^3 * ?L i j k + (s k i)^3 * ?L j k i + (s i j)^3 * ?L k i j)
         + ?\<kappa> i j k * (?m i j k * ?L i j k + ?m j k i * ?L j k i + ?m k i j * ?L k i j)
         + 2 * ?\<kappa> i j k * (s k i * s i j * ?L i j k + s i j * s j k * ?L j k i + s j k * s k i * ?L k i j) = 0"
      by (rule triple_square_identity[OF L nn[OF h(2)] nn[OF h(3)] nn[OF h(1)] m _ TL(2) TL(3)]) (use TL(1,2) in simp)
    thus ?thesis unfolding Q_def R_def A_def B_def C_def p by (simp add: algebra_simps)
  qed
  have "triple_sum (\<lambda>i j k. Q i j k + R i j k) = 0"
    unfolding triple_sum_def using QR by (intro sum.neutral ballI) simp
  hence Q0: "triple_sum Q = 0" unfolding triple_sum_add R0 by simp
  have nonneg: "0 \<le> (if i \<noteq> j \<and> j \<noteq> k \<and> k \<noteq> i then Q i j k else 0)" for i j k by (simp add: Q_def)
  have "(if i \<noteq> j \<and> j \<noteq> k \<and> k \<noteq> i then Q i j k else 0) = 0"
    using Q0 unfolding triple_sum_def by (simp only: sum_nonneg_eq_0_iff[OF finite] sum_nonneg nonneg ball_UNIV simp_thms)
  hence "Q i j k = 0" using ij jk ki by simp
  thus ?thesis unfolding Q_def by (simp add: add_nonneg_eq_0_iff)
qed

end
