theory Nearly_Diagonal
  imports Two_Movers Entanglement_Breaking_Rank.Invariant_States
begin

section \<open>Scaled limits of nearly diagonal matrices\<close>

lemma tendsto_mscale: "c \<longlonglongrightarrow> c' \<Longrightarrow> F \<longlonglongrightarrow> G \<Longrightarrow> (\<lambda>n. mscale (c n) (F n)) \<longlonglongrightarrow> mscale c' G"
  for c :: "nat \<Rightarrow> complex" and F :: "nat \<Rightarrow> complex ^ 'd::finite ^ 'd"
  by (intro vec_tendstoI) (simp add: tendsto_mult tendsto_vec_nth)

lemma tendsto_matrix_vector: "F \<longlonglongrightarrow> G \<Longrightarrow> v \<longlonglongrightarrow> w \<Longrightarrow> (\<lambda>n. F n *v v n) \<longlonglongrightarrow> G *v w"
  for F :: "nat \<Rightarrow> complex ^ 'd::finite ^ 'd"
  unfolding matrix_vector_mult_def by (intro vec_tendstoI) (simp, intro tendsto_sum tendsto_mult tendsto_vec_nth)

lemma tendsto_by_vectors:
  fixes F :: "nat \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes "\<And>w. (\<lambda>n. F n *v w) \<longlonglongrightarrow> G *v w" shows "F \<longlonglongrightarrow> G"
proof (intro vec_tendstoI)
  fix i j
  have "(M *v axis j 1) $ i = M $ i $ j" for M :: "complex ^ 'd ^ 'd" by (simp add: matrix_vector_mul_component inner_axis' cart_eq_inner_axis matrix_vector_mult_def axis_def if_distrib cong: if_cong)
  thus "(\<lambda>n. F n $ i $ j) \<longlonglongrightarrow> G $ i $ j" using tendsto_vec_nth[OF assms[of "axis j 1"], of i] by simp
qed

lemma matrix_power_limit: "F \<longlonglongrightarrow> G \<Longrightarrow> (\<lambda>n. matrix_power (F n) k) \<longlonglongrightarrow> matrix_power G k" for F :: "nat \<Rightarrow> complex ^ 'd::finite ^ 'd"
  by (induction k) (simp_all add: matrix_limits(1))

definition nearly_diagonal :: "(nat \<Rightarrow> complex) \<Rightarrow> 'k set \<Rightarrow> (nat \<Rightarrow> 'k \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> (nat \<Rightarrow> complex ^ 'd ^ 'd) \<Rightarrow> bool" where
  "nearly_diagonal m K y B \<longleftrightarrow> (\<exists>\<beta> \<beta>'. (\<forall>k\<in>K. (\<lambda>n. \<beta> n k) \<longlonglongrightarrow> \<beta>' k) \<and> (\<lambda>n. mscale (m n) (B n - spectral K (y n) (\<beta> n))) \<longlonglongrightarrow> 0)"

lemma matrix_diff_products: "A ** B - C ** D = (A - C) ** B + C ** (B - D)" for A B C D :: "complex ^ 'd::finite ^ 'd"
  by (simp add: matrix_matrix_mult_def vec_eq_iff sum_subtractf[symmetric] sum.distrib[symmetric] algebra_simps)

lemma mscale_sums: "mscale c (A + B) = mscale c A + mscale c B" "mscale c (A - B) = mscale c A - mscale c B" for A B :: "complex ^ 'd::finite ^ 'd"
  by (simp_all add: vec_eq_iff algebra_simps)

lemma spectral_product:
  fixes y :: "nat \<Rightarrow> 'k \<Rightarrow> complex ^ 'd::finite"
  assumes K: "finite K" and one: "\<And>n k. k \<in> K \<Longrightarrow> cinner (y n k) (y n k) = 1"
    and gram: "\<And>j k. j \<in> K \<Longrightarrow> k \<in> K \<Longrightarrow> j \<noteq> k \<Longrightarrow> (\<lambda>n. m n * cinner (y n j) (y n k)) \<longlonglongrightarrow> 0" and y: "\<And>k. k \<in> K \<Longrightarrow> (\<lambda>n. y n k) \<longlonglongrightarrow> Y k"
    and \<beta>: "\<And>k. k \<in> K \<Longrightarrow> (\<lambda>n. \<beta> n k) \<longlonglongrightarrow> \<beta>' k" and \<gamma>: "\<And>k. k \<in> K \<Longrightarrow> (\<lambda>n. \<gamma> n k) \<longlonglongrightarrow> \<gamma>' k"
  shows "(\<lambda>n. mscale (m n) (spectral K (y n) (\<beta> n) ** spectral K (y n) (\<gamma> n) - spectral K (y n) (\<lambda>k. \<beta> n k * \<gamma> n k))) \<longlonglongrightarrow> 0"
proof (rule tendsto_by_vectors)
  fix w
  let ?f = "\<lambda>n j k. ((m n * cinner (y n j) (y n k)) * (\<beta> n j * \<gamma> n k * cinner (y n k) w)) *s y n j"
  have eq: "mscale (m n) (spectral K (y n) (\<beta> n) ** spectral K (y n) (\<gamma> n) - spectral K (y n) (\<lambda>k. \<beta> n k * \<gamma> n k)) *v w
      = (\<Sum>j\<in>K. \<Sum>k\<in>K - {j}. ?f n j k)" for n
  proof -
    have "spectral K (y n) (\<beta> n) *v (spectral K (y n) (\<gamma> n) *v w) = (\<Sum>j\<in>K. \<Sum>k\<in>K. (\<beta> n j * \<gamma> n k * cinner (y n k) w * cinner (y n j) (y n k)) *s y n j)"
      unfolding spectral_vector[of K "y n" "\<beta> n"] spectral_form by (intro sum.cong refl) (simp add: sum_distrib_left vec.scale_sum_left mult_ac)
    also have "\<dots> = (\<Sum>j\<in>K. (\<beta> n j * \<gamma> n j * cinner (y n j) w) *s y n j + (\<Sum>k\<in>K - {j}. (\<beta> n j * \<gamma> n k * cinner (y n k) w * cinner (y n j) (y n k)) *s y n j))"
      by (intro sum.cong refl) (simp add: sum.remove[OF K] one)
    finally have "spectral K (y n) (\<beta> n) *v (spectral K (y n) (\<gamma> n) *v w) - spectral K (y n) (\<lambda>k. \<beta> n k * \<gamma> n k) *v w
        = (\<Sum>j\<in>K. \<Sum>k\<in>K - {j}. (\<beta> n j * \<gamma> n k * cinner (y n k) w * cinner (y n j) (y n k)) *s y n j)"
      unfolding sum.distrib spectral_vector[of K "y n" "\<lambda>k. \<beta> n k * \<gamma> n k"] by simp
    thus ?thesis unfolding mscale_vector matrix_vector_mult_diff_rdistrib matrix_vector_mul_assoc[symmetric]
      by (simp add: vec.scale_sum_right vec.scale_scale mult_ac)
  qed
  have "(\<lambda>n. \<Sum>j\<in>K. \<Sum>k\<in>K - {j}. ?f n j k) \<longlonglongrightarrow> (\<Sum>j\<in>K. \<Sum>k\<in>K - {j}. (0 * (\<beta>' j * \<gamma>' k * cinner (Y k) w)) *s Y j)"
    by (intro tendsto_sum tendsto_scale_vector tendsto_mult tendsto_cinner gram y \<beta> \<gamma> tendsto_const) auto
  thus "(\<lambda>n. mscale (m n) (spectral K (y n) (\<beta> n) ** spectral K (y n) (\<gamma> n) - spectral K (y n) (\<lambda>k. \<beta> n k * \<gamma> n k)) *v w) \<longlonglongrightarrow> 0 *v w"
    unfolding eq by simp
qed

context
  fixes K :: "'k set" and m :: "nat \<Rightarrow> complex" and y :: "nat \<Rightarrow> 'k \<Rightarrow> complex ^ 'd::finite" and Y :: "'k \<Rightarrow> complex ^ 'd"
  assumes K: "finite K" and one: "\<And>n k. k \<in> K \<Longrightarrow> cinner (y n k) (y n k) = 1"
    and gram: "\<And>j k. j \<in> K \<Longrightarrow> k \<in> K \<Longrightarrow> j \<noteq> k \<Longrightarrow> (\<lambda>n. m n * cinner (y n j) (y n k)) \<longlonglongrightarrow> 0" and y: "\<And>k. k \<in> K \<Longrightarrow> (\<lambda>n. y n k) \<longlonglongrightarrow> Y k"
begin

lemma nearly_diagonal_mult:
  assumes B: "nearly_diagonal m K y B" and C: "nearly_diagonal m K y C" "C \<longlonglongrightarrow> C'"
  shows "nearly_diagonal m K y (\<lambda>n. B n ** C n)"
proof -
  obtain \<beta> \<beta>' where \<beta>: "\<And>k. k \<in> K \<Longrightarrow> (\<lambda>n. \<beta> n k) \<longlonglongrightarrow> \<beta>' k" and 1: "(\<lambda>n. mscale (m n) (B n - spectral K (y n) (\<beta> n))) \<longlonglongrightarrow> 0"
    using B unfolding nearly_diagonal_def by blast
  obtain \<gamma> \<gamma>' where \<gamma>: "\<And>k. k \<in> K \<Longrightarrow> (\<lambda>n. \<gamma> n k) \<longlonglongrightarrow> \<gamma>' k" and 2: "(\<lambda>n. mscale (m n) (C n - spectral K (y n) (\<gamma> n))) \<longlonglongrightarrow> 0"
    using C unfolding nearly_diagonal_def by blast
  let ?B = "\<lambda>n. spectral K (y n) (\<beta> n)" and ?C = "\<lambda>n. spectral K (y n) (\<gamma> n)"
  have "(\<lambda>n. (mscale (m n) (B n - ?B n) ** C n + ?B n ** mscale (m n) (C n - ?C n)) + mscale (m n) (?B n ** ?C n - spectral K (y n) (\<lambda>k. \<beta> n k * \<gamma> n k)))
      \<longlonglongrightarrow> (0 ** C' + spectral K Y \<beta>' ** 0) + 0"
    by (intro tendsto_add matrix_limits(1) 1 2 C(2) spectral_tendsto \<beta> y spectral_product[OF K one gram y \<beta> \<gamma>])
  moreover have "(mscale (m n) (B n - ?B n) ** C n + ?B n ** mscale (m n) (C n - ?C n)) + mscale (m n) (?B n ** ?C n - spectral K (y n) (\<lambda>k. \<beta> n k * \<gamma> n k))
      = mscale (m n) (B n ** C n - spectral K (y n) (\<lambda>k. \<beta> n k * \<gamma> n k))" for n
  proof -
    have "B n ** C n - spectral K (y n) (\<lambda>k. \<beta> n k * \<gamma> n k) = ((B n - ?B n) ** C n + ?B n ** (C n - ?C n)) + (?B n ** ?C n - spectral K (y n) (\<lambda>k. \<beta> n k * \<gamma> n k))"
      unfolding matrix_diff_products[symmetric] by simp
    thus ?thesis by (simp only: mscale_sums(1) mult_mscale)
  qed
  ultimately have L: "(\<lambda>n. mscale (m n) (B n ** C n - spectral K (y n) (\<lambda>k. \<beta> n k * \<gamma> n k))) \<longlonglongrightarrow> 0" by simp
  have M: "\<forall>k\<in>K. (\<lambda>n. \<beta> n k * \<gamma> n k) \<longlonglongrightarrow> \<beta>' k * \<gamma>' k" by (intro ballI tendsto_mult \<beta> \<gamma>)
  show ?thesis unfolding nearly_diagonal_def
    by (rule exI[of _ "\<lambda>n k. \<beta> n k * \<gamma> n k"], rule exI[of _ "\<lambda>k. \<beta>' k * \<gamma>' k"]) (rule conjI[OF M L])
qed

lemma nearly_diagonal_spectral: "(\<And>k. k \<in> K \<Longrightarrow> (\<lambda>n. \<beta> n k) \<longlonglongrightarrow> \<beta>' k) \<Longrightarrow> nearly_diagonal m K y (\<lambda>n. spectral K (y n) (\<beta> n))"
  unfolding nearly_diagonal_def by (rule exI[of _ \<beta>], rule exI[of _ \<beta>']) (simp add: vec_eq_iff)

lemma nearly_diagonal_power:
  assumes B: "nearly_diagonal m K y B" "B \<longlonglongrightarrow> B'"
  shows "nearly_diagonal m K y (\<lambda>n. matrix_power (B n) (Suc k))"
proof (induction k)
  case (Suc k)
  show ?case unfolding matrix_power.simps(2)[of _ "Suc k"] by (rule nearly_diagonal_mult[OF B(1) Suc matrix_power_limit[OF B(2)]])
qed (use B in simp)

lemma spectral_commute:
  assumes "\<And>k. k \<in> K \<Longrightarrow> (\<lambda>n. \<beta> n k) \<longlonglongrightarrow> \<beta>' k" "\<And>k. k \<in> K \<Longrightarrow> (\<lambda>n. \<gamma> n k) \<longlonglongrightarrow> \<gamma>' k"
  shows "(\<lambda>n. mscale (m n) (spectral K (y n) (\<beta> n) ** spectral K (y n) (\<gamma> n) - spectral K (y n) (\<gamma> n) ** spectral K (y n) (\<beta> n))) \<longlonglongrightarrow> 0"
proof -
  have P1: "(\<lambda>n. mscale (m n) (spectral K (y n) (\<beta> n) ** spectral K (y n) (\<gamma> n) - spectral K (y n) (\<lambda>k. \<beta> n k * \<gamma> n k))) \<longlonglongrightarrow> 0"
    by (rule spectral_product[OF K one gram y assms])
  have P2: "(\<lambda>n. mscale (m n) (spectral K (y n) (\<gamma> n) ** spectral K (y n) (\<beta> n) - spectral K (y n) (\<lambda>k. \<gamma> n k * \<beta> n k))) \<longlonglongrightarrow> 0"
    by (rule spectral_product[OF K one gram y assms(2,1)])
  have "(\<lambda>n. mscale (m n) (spectral K (y n) (\<beta> n) ** spectral K (y n) (\<gamma> n) - spectral K (y n) (\<lambda>k. \<beta> n k * \<gamma> n k))
      - mscale (m n) (spectral K (y n) (\<gamma> n) ** spectral K (y n) (\<beta> n) - spectral K (y n) (\<lambda>k. \<gamma> n k * \<beta> n k))) \<longlonglongrightarrow> 0 - 0"
    by (rule tendsto_diff[OF P1 P2])
  thus ?thesis unfolding mscale_sums(2)[symmetric] mult.commute[of "\<gamma> _ _"] by simp
qed

end

section \<open>Constant diagonals\<close>

context
  fixes t :: "nat \<Rightarrow> real" and x y :: "nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite" and X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd"
    and e :: "'d \<Rightarrow> complex ^ 'd" and a :: "'d \<times> 'd \<Rightarrow> 'd" and \<kappa> :: "'d \<Rightarrow> 'd \<times> 'd" and m :: "nat \<Rightarrow> complex"
  assumes A: "aligned_limit t x y X Y e a \<kappa>" and d: "2 \<le> CARD('d)" and m: "(\<lambda>n. m n * of_real (t n)) \<longlonglongrightarrow> 0"
begin

lemmas ZD = zero_limitD[OF Z[OF A d]]

lemma weight_lim: "(\<lambda>n. complex_of_real (1 / (real CARD('d) + t n))) \<longlonglongrightarrow> of_real (1 / (real CARD('d) + 0))"
  by (intro tendsto_of_real tendsto_divide tendsto_add tendsto_const ZD(5)) simp

lemma scaled_gram:
  assumes jk: "a j = a k" "j \<noteq> k" shows "(\<lambda>n. m n * cinner (y n j) (y n k)) \<longlonglongrightarrow> 0"
proof (rule Lim_transform_eventually)
  have o: "(\<lambda>n. cinner (x n k) (x n j)) \<longlonglongrightarrow> 1" using overlap_bounded[OF A d, of k j] jk(1) by (simp add: e_orth[OF A d])
  have "(\<lambda>n. (m n * of_real (t n)) * of_real (1 / (real CARD('d) + t n)) * inverse (cinner (x n k) (x n j))) \<longlonglongrightarrow> 0 * of_real (1 / (real CARD('d) + 0)) * inverse 1"
    by (intro tendsto_mult m weight_lim tendsto_inverse o) simp
  thus "(\<lambda>n. (m n * of_real (t n)) * of_real (1 / (real CARD('d) + t n)) * inverse (cinner (x n k) (x n j))) \<longlonglongrightarrow> 0" by simp
  have "eventually (\<lambda>n. cinner (x n k) (x n j) \<noteq> 0) sequentially" by (rule tendsto_imp_eventually_ne[OF o]) simp
  thus "eventually (\<lambda>n. (m n * of_real (t n)) * of_real (1 / (real CARD('d) + t n)) * inverse (cinner (x n k) (x n j)) = m n * cinner (y n j) (y n k)) sequentially"
  proof (rule eventually_mono)
    fix n assume z: "cinner (x n k) (x n j) \<noteq> 0"
    have "complex_of_real (t n) * of_real (1 / (real CARD('d) + t n)) = cinner (x n k) (x n j) * cinner (y n j) (y n k)"
      using normal_decompositionD(4)[OF ZD(1) jk(2)[symmetric], of n] unfolding tau_def of_real_mult[symmetric] by simp
    hence "(m n * of_real (t n)) * of_real (1 / (real CARD('d) + t n)) * inverse (cinner (x n k) (x n j))
        = m n * cinner (y n j) (y n k) * (cinner (x n k) (x n j) * inverse (cinner (x n k) (x n j)))" by algebra
    thus "(m n * of_real (t n)) * of_real (1 / (real CARD('d) + t n)) * inverse (cinner (x n k) (x n j)) = m n * cinner (y n j) (y n k)" unfolding right_inverse[OF z] by simp
  qed
qed

lemma fibre_gram: "j \<in> fibre a i \<Longrightarrow> k \<in> fibre a i \<Longrightarrow> j \<noteq> k \<Longrightarrow> (\<lambda>n. m n * cinner (y n j) (y n k)) \<longlonglongrightarrow> 0"
  by (rule scaled_gram) (simp_all add: fibre_def)

lemma fibre_power:
  assumes "nearly_diagonal m (fibre a i) y B" "B \<longlonglongrightarrow> B'" shows "nearly_diagonal m (fibre a i) y (\<lambda>n. matrix_power (B n) (Suc k))"
  by (rule nearly_diagonal_power[where K = "fibre a i" and Y = Y and B' = B'])
    (rule finite normal_decompositionD(2)[OF ZD(1)] fibre_gram[of _ i] ZD(7) assms | assumption)+

lemma fibre_spectral:
  assumes "\<And>k. (\<lambda>n. \<beta> n k) \<longlonglongrightarrow> \<beta>' k" shows "nearly_diagonal m (fibre a i) y (\<lambda>n. spectral (fibre a i) (y n) (\<beta> n))"
  by (rule nearly_diagonal_spectral[where K = "fibre a i" and Y = Y and \<beta>' = \<beta>'])
    (rule finite normal_decompositionD(2)[OF ZD(1)] fibre_gram[of _ i] ZD(7) assms | assumption)+

lemma fibre_commute:
  assumes "\<And>k. (\<lambda>n. \<beta> n k) \<longlonglongrightarrow> \<beta>' k" "\<And>k. (\<lambda>n. \<gamma> n k) \<longlonglongrightarrow> \<gamma>' k"
  shows "(\<lambda>n. mscale (m n) (spectral (fibre a i) (y n) (\<beta> n) ** spectral (fibre a i) (y n) (\<gamma> n) - spectral (fibre a i) (y n) (\<gamma> n) ** spectral (fibre a i) (y n) (\<beta> n))) \<longlonglongrightarrow> 0"
  by (rule spectral_commute[where K = "fibre a i" and Y = Y and \<beta>' = \<beta>' and \<gamma>' = \<gamma>'])
    (rule finite normal_decompositionD(2)[OF ZD(1)] fibre_gram[of _ i] ZD(7) assms | assumption)+

lemmas first_coefficient = first_phase_lim[OF A d, unfolded first_phase_def[OF A d]]
lemmas second_coefficient = second_phase_lim[OF A d, unfolded second_phase_def[OF A d]]

lemma movers_nearly_diagonal:
  "nearly_diagonal m (fibre a i) y (first_mover t x y a \<kappa> i p)" "nearly_diagonal m (fibre a p) y (second_mover t x y a \<kappa> i p)"
  unfolding first_mover_def second_mover_def by (rule fibre_spectral[OF first_coefficient], rule fibre_spectral[OF second_coefficient])

lemma movers_commute:
  "(\<lambda>n. mscale (m n) (first_mover t x y a \<kappa> i p n ** second_mover t x y a \<kappa> r i n - second_mover t x y a \<kappa> r i n ** first_mover t x y a \<kappa> i p n)) \<longlonglongrightarrow> 0"
  "(\<lambda>n. mscale (m n) (first_mover t x y a \<kappa> i p n ** first_mover t x y a \<kappa> i r n - first_mover t x y a \<kappa> i r n ** first_mover t x y a \<kappa> i p n)) \<longlonglongrightarrow> 0"
  "(\<lambda>n. mscale (m n) (second_mover t x y a \<kappa> p i n ** second_mover t x y a \<kappa> r i n - second_mover t x y a \<kappa> r i n ** second_mover t x y a \<kappa> p i n)) \<longlonglongrightarrow> 0"
  unfolding first_mover_def second_mover_def by (rule fibre_commute first_coefficient second_coefficient)+

lemma scaled_diagonal:
  assumes B: "nearly_diagonal m (fibre a i) y B"
  shows "\<exists>c. \<forall>r. (\<lambda>n. m n * cinner (x n (\<kappa> r)) (B n *v x n (\<kappa> r)) - c n) \<longlonglongrightarrow> 0"
proof -
  let ?K = "fibre a i" and ?w = "\<lambda>n. complex_of_real (1 / (real CARD('d) + t n))"
  obtain \<beta> \<beta>' where \<beta>: "\<And>k. k \<in> ?K \<Longrightarrow> (\<lambda>n. \<beta> n k) \<longlonglongrightarrow> \<beta>' k" and 1: "(\<lambda>n. mscale (m n) (B n - spectral ?K (y n) (\<beta> n))) \<longlonglongrightarrow> 0"
    using B unfolding nearly_diagonal_def by blast
  have "(\<lambda>n. m n * cinner (x n (\<kappa> r)) (B n *v x n (\<kappa> r)) - m n * (\<Sum>k\<in>?K. \<beta> n k * ?w n)) \<longlonglongrightarrow> 0" for r
  proof -
    let ?x = "\<lambda>n. x n (\<kappa> r)"
    let ?f = "\<lambda>k n. m n * (\<beta> n k * (cinner (y n k) (?x n) * cinner (?x n) (y n k) - ?w n))"
    have f: "?f k \<longlonglongrightarrow> 0" if k: "k \<in> ?K" for k
    proof (cases "k = \<kappa> r")
      case False
      have 0: "?f k n = 0" for n
        unfolding cinner_mult_flip normal_relations(2)[OF ZD(1,2) dt(2,1)[OF A d] False] by simp
      show ?thesis by (simp only: 0 tendsto_const)
    next
      case True
      have "?f k n = (m n * of_real (t n)) * (\<beta> n k * of_real (real CARD('d)) * ?w n)" for n
      proof -
        have D: "0 < real CARD('d) + t n" by (rule dt(1)[OF A d])
        have "(nu CARD('d) (t n))\<^sup>2 - 1 / (real CARD('d) + t n) = t n * (real CARD('d) * (1 / (real CARD('d) + t n)))"
          unfolding nu_def using D ZD(4)[of n] by (simp add: diff_divide_distrib[symmetric])
        moreover have "cinner (y n k) (?x n) * cinner (?x n) (y n k) - ?w n = of_real ((nu CARD('d) (t n))\<^sup>2 - 1 / (real CARD('d) + t n))"
          unfolding cinner_mult_flip unfolding True normal_decompositionD(3)[OF ZD(1)] by simp
        ultimately show ?thesis by simp
      qed
      moreover have "(\<lambda>n. (m n * of_real (t n)) * (\<beta> n k * of_real (real CARD('d)) * ?w n)) \<longlonglongrightarrow> 0 * (\<beta>' k * of_real (real CARD('d)) * of_real (1 / (real CARD('d) + 0)))"
        by (intro tendsto_mult m \<beta> k tendsto_const weight_lim)
      ultimately show ?thesis by (simp only: mult_zero_left)
    qed
    have "(\<lambda>n. cinner (?x n) (mscale (m n) (B n - spectral ?K (y n) (\<beta> n)) *v ?x n) + (\<Sum>k\<in>?K. ?f k n)) \<longlonglongrightarrow> cinner (e r) (0 *v e r) + (\<Sum>k\<in>?K. 0)"
      by (intro tendsto_add tendsto_sum f tendsto_cinner ref_lim[OF A d] tendsto_matrix_vector 1)
    moreover have "cinner (?x n) (mscale (m n) (B n - spectral ?K (y n) (\<beta> n)) *v ?x n) + (\<Sum>k\<in>?K. ?f k n)
        = m n * cinner (?x n) (B n *v ?x n) - m n * (\<Sum>k\<in>?K. \<beta> n k * ?w n)" for n
    proof -
      have "(\<Sum>k\<in>?K. ?f k n) = m n * cinner (?x n) (spectral ?K (y n) (\<beta> n) *v ?x n) - m n * (\<Sum>k\<in>?K. \<beta> n k * ?w n)"
        unfolding spectral_form sum_distrib_left sum_subtractf[symmetric] by (intro sum.cong refl) (simp add: algebra_simps)
      thus ?thesis unfolding mscale_vector cinner_scale_right matrix_vector_mult_diff_rdistrib cinner_diff by (simp add: algebra_simps)
    qed
    ultimately show ?thesis by simp
  qed
  hence "\<forall>r. (\<lambda>n. m n * cinner (x n (\<kappa> r)) (B n *v x n (\<kappa> r)) - m n * (\<Sum>k\<in>?K. \<beta> n k * ?w n)) \<longlonglongrightarrow> 0" ..
  thus ?thesis by (rule exI[of _ "\<lambda>n. m n * (\<Sum>k\<in>?K. \<beta> n k * ?w n)"])
qed

text \<open>A scaled limit of differences of nearly diagonal matrices has equal diagonal entries in the basis $e$.\<close>

theorem equal_diagonal_entries:
  assumes B: "nearly_diagonal m (fibre a i) y B" and C: "nearly_diagonal m (fibre a p) y C" and L: "(\<lambda>n. mscale (m n) (B n - C n)) \<longlonglongrightarrow> L"
  shows "cinner (e r) (L *v e r) = cinner (e s) (L *v e s)"
proof -
  obtain b where b: "\<And>r. (\<lambda>n. m n * cinner (x n (\<kappa> r)) (B n *v x n (\<kappa> r)) - b n) \<longlonglongrightarrow> 0" using scaled_diagonal[OF B] by blast
  obtain c where c: "\<And>r. (\<lambda>n. m n * cinner (x n (\<kappa> r)) (C n *v x n (\<kappa> r)) - c n) \<longlonglongrightarrow> 0" using scaled_diagonal[OF C] by blast
  have lim: "(\<lambda>n. b n - c n) \<longlonglongrightarrow> cinner (e r) (L *v e r)" for r
  proof -
    let ?x = "\<lambda>n. x n (\<kappa> r)"
    have "(\<lambda>n. cinner (?x n) (mscale (m n) (B n - C n) *v ?x n) - (m n * cinner (?x n) (B n *v ?x n) - b n) + (m n * cinner (?x n) (C n *v ?x n) - c n))
        \<longlonglongrightarrow> cinner (e r) (L *v e r) - 0 + 0"
      by (intro tendsto_add tendsto_diff b c tendsto_cinner ref_lim[OF A d] tendsto_matrix_vector L)
    moreover have "cinner (?x n) (mscale (m n) (B n - C n) *v ?x n) - (m n * cinner (?x n) (B n *v ?x n) - b n) + (m n * cinner (?x n) (C n *v ?x n) - c n) = b n - c n" for n
      unfolding mscale_vector cinner_scale_right matrix_vector_mult_diff_rdistrib cinner_diff by (simp add: algebra_simps)
    ultimately show ?thesis by simp
  qed
  show ?thesis by (rule LIMSEQ_unique[OF lim lim])
qed

end

end
