theory Near_Orthonormal_Frames
  imports Entanglement_Breaking_Rank.Limit_At_One Entanglement_Breaking_Rank.Equiangular_Frame Entanglement_Breaking_Rank.Projection_Orbits
begin

section \<open>Frames that are nearly orthonormal\<close>

text \<open>If $x_1,\dots,x_d$ are unit vectors close to an orthonormal basis with $\langle x_p,x_q\rangle=o(s)$ for $p\ne q$,
then $\langle u,v\rangle=\sum_q\langle u,x_q\rangle\langle x_q,v\rangle+o(s)$.\<close>

lemma norm_vec_le_sum: "norm v \<le> (\<Sum>i\<in>UNIV. norm (v $ i))" for v :: "'a::real_normed_vector ^ 'n::finite"
  unfolding norm_vec_def by (rule L2_set_le_sum) simp

lemma norm_matrix_le: "norm M \<le> real CARD('d) * (real CARD('d) * B)" if "\<And>i j. cmod (M $ i $ j) \<le> B" for M :: "complex ^ 'd::finite ^ 'd"
proof -
  have row: "norm (M $ i) \<le> real CARD('d) * B" for i
  proof -
    have "norm (M $ i) \<le> (\<Sum>j\<in>UNIV. cmod (M $ i $ j))" by (rule norm_vec_le_sum)
    also have "\<dots> \<le> (\<Sum>j\<in>(UNIV :: 'd set). B)" by (intro sum_mono that)
    finally show ?thesis by simp
  qed
  have "norm M \<le> (\<Sum>i\<in>UNIV. norm (M $ i))" by (rule norm_vec_le_sum)
  also have "\<dots> \<le> (\<Sum>i\<in>(UNIV :: 'd set). real CARD('d) * B)" by (intro sum_mono row)
  finally show ?thesis by simp
qed

lemma entry_le_norm: "cmod (M $ i $ j) \<le> norm M" for M :: "complex ^ 'd::finite ^ 'd"
  using Finite_Cartesian_Product.norm_nth_le[of "M $ i" j] Finite_Cartesian_Product.norm_nth_le[of M i] by linarith

definition cube :: "'d::finite itself \<Rightarrow> real" where "cube _ = real CARD('d) * (real CARD('d) * real CARD('d))"

lemma cube_pos: "0 < cube TYPE('d::finite)"
  unfolding cube_def by simp

lemma norm_product_le: "norm (A ** B) \<le> cube TYPE('d) * (norm A * norm B)" for A B :: "complex ^ 'd::finite ^ 'd"
proof -
  have "cmod ((A ** B) $ i $ j) \<le> real CARD('d) * (norm A * norm B)" for i j
  proof -
    have "cmod ((A ** B) $ i $ j) \<le> (\<Sum>k\<in>UNIV. cmod (A $ i $ k * B $ k $ j))" unfolding matrix_matrix_mult_def by (simp add: norm_sum del: norm_mult)
    also have "\<dots> \<le> (\<Sum>k\<in>(UNIV :: 'd set). norm A * norm B)" unfolding norm_mult by (intro sum_mono mult_mono entry_le_norm) simp_all
    finally show ?thesis by simp
  qed
  from norm_matrix_le[OF this] show ?thesis unfolding cube_def by (simp add: mult.assoc)
qed

lemma form_le_norm: "cmod (cinner u (M *v v)) \<le> real CARD('d) * (real CARD('d) * (norm u * norm M * norm v))" for M :: "complex ^ 'd::finite ^ 'd"
proof -
  have "cinner u (M *v v) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cnj (u $ i) * (M $ i $ j * v $ j))"
    unfolding cinner_def matrix_vector_mult_def by (simp add: sum_distrib_left)
  hence "cmod (cinner u (M *v v)) \<le> (\<Sum>i\<in>UNIV. cmod (\<Sum>j\<in>UNIV. cnj (u $ i) * (M $ i $ j * v $ j)))" by (simp add: norm_sum)
  also have "\<dots> \<le> (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cmod (cnj (u $ i) * (M $ i $ j * v $ j)))" by (intro sum_mono norm_sum)
  also have "\<dots> \<le> (\<Sum>i\<in>(UNIV :: 'd set). \<Sum>j\<in>(UNIV :: 'd set). norm u * norm M * norm v)"
    unfolding norm_mult complex_mod_cnj mult.assoc
    by (intro sum_mono mult_mono entry_le_norm Finite_Cartesian_Product.norm_nth_le) simp_all
  finally show ?thesis by simp
qed

definition column_matrix :: "('d \<Rightarrow> complex ^ 'd) \<Rightarrow> complex ^ 'd::finite ^ 'd" where
  "column_matrix x = (\<chi> i q. x q $ i)"

lemma column_gram: "(adj (column_matrix x) ** column_matrix x) $ p $ q = cinner (x p) (x q)"
  by (simp add: matrix_matrix_mult_def adj_def column_matrix_def cinner_def)

lemma column_expand: "cinner u ((column_matrix x ** adj (column_matrix x)) *v v) = (\<Sum>q\<in>UNIV. cinner u (x q) * cinner (x q) v)"
proof -
  have "(column_matrix x ** adj (column_matrix x)) *v v = (\<Sum>q\<in>UNIV. cinner (x q) v *s x q)"
    unfolding matrix_vector_mul_assoc[symmetric] by (simp add: vec_eq_iff matrix_vector_mult_def adj_def column_matrix_def cinner_def mult.commute)
  hence "cinner u ((column_matrix x ** adj (column_matrix x)) *v v) = (\<Sum>i\<in>UNIV. \<Sum>q\<in>UNIV. cnj (u $ i) * (cinner (x q) v * x q $ i))"
    by (simp add: cinner_def[of u] sum_distrib_left)
  also have "\<dots> = (\<Sum>q\<in>UNIV. \<Sum>i\<in>UNIV. cnj (u $ i) * (cinner (x q) v * x q $ i))" by (rule sum.swap)
  also have "\<dots> = (\<Sum>q\<in>UNIV. cinner u (x q) * cinner (x q) v)" by (simp add: cinner_def[of u] sum_distrib_left sum_distrib_right mult_ac)
  finally show ?thesis .
qed

lemma column_unitary: "(\<And>p q. cinner (e p) (e q) = (if p = q then 1 else 0)) \<Longrightarrow> column_matrix e ** adj (column_matrix e) = mat 1"
proof -
  assume e: "\<And>p q. cinner (e p) (e q) = (if p = q then 1 else 0)"
  have "adj (column_matrix e) ** column_matrix e = mat 1" by (simp add: vec_eq_iff column_gram e mat_def)
  thus ?thesis using matrix_left_right_inverse by blast
qed

theorem nearly_orthonormal_expansion:
  fixes x :: "nat \<Rightarrow> 'd \<Rightarrow> complex ^ 'd::finite" and s :: "nat \<Rightarrow> real"
  assumes unit: "\<And>n q. cinner (x n q) (x n q) = 1" and lim: "\<And>q. (\<lambda>n. x n q) \<longlonglongrightarrow> e q" and e: "\<And>p q. cinner (e p) (e q) = (if p = q then 1 else 0)"
    and s: "\<And>n. 0 < s n" and off: "\<And>p q. p \<noteq> q \<Longrightarrow> (\<lambda>n. cinner (x n p) (x n q) / of_real (s n)) \<longlonglongrightarrow> 0"
    and u: "\<And>n. norm (u n) \<le> 1" and v: "\<And>n. norm (v n) \<le> 1"
  shows "(\<lambda>n. (cinner (u n) (v n) - (\<Sum>q\<in>UNIV. cinner (u n) (x n q) * cinner (x n q) (v n))) / of_real (s n)) \<longlonglongrightarrow> 0"
proof -
  let ?d = "real CARD('d)" and ?C = "cube TYPE('d)"
  define U where "U n = column_matrix (x n)" for n
  define E where "E n = mat 1 - adj (U n) ** U n" for n
  define D where "D n = mat 1 - U n ** adj (U n)" for n
  have rec: "D n = D n ** D n + U n ** E n ** adj (U n)" for n
  proof -
    have "U n ** E n = D n ** U n" unfolding E_def D_def by (simp add: mult_diff matrix_mul_assoc)
    hence "U n ** E n ** adj (U n) = D n ** (U n ** adj (U n))" by (simp add: matrix_mul_assoc)
    moreover have "D n ** D n = D n - D n ** (U n ** adj (U n))" by (subst (2) D_def) (simp add: mult_diff)
    ultimately show ?thesis by simp
  qed
  have nx: "norm (x n q) = 1" for n q
  proof -
    have "(norm (x n q))\<^sup>2 = 1" using unit[of n q] unfolding cinner_self_norm by (simp only: of_real_eq_1_iff)
    thus ?thesis using norm_ge_zero[of "x n q"] by (auto simp: power2_eq_1_iff)
  qed
  have nU: "norm (U n) \<le> ?d * (?d * 1)" "norm (adj (U n)) \<le> ?d * (?d * 1)" for n
    by (rule norm_matrix_le; use Finite_Cartesian_Product.norm_nth_le[of "x n _" _] nx in \<open>simp add: U_def column_matrix_def adj_def\<close>)+
  have DL: "D \<longlonglongrightarrow> 0"
  proof (rule vec_tendstoI, rule vec_tendstoI)
    fix i j
    have "(\<lambda>n. D n $ i $ j) = (\<lambda>n. (if i = j then 1 else 0) - (\<Sum>q\<in>UNIV. x n q $ i * cnj (x n q $ j)))"
      by (simp add: D_def U_def matrix_matrix_mult_def column_matrix_def adj_def mat_def)
    moreover have "\<dots> \<longlonglongrightarrow> (if i = j then 1 else 0) - (\<Sum>q\<in>UNIV. e q $ i * cnj (e q $ j))" by (intro tendsto_intros lim)
    moreover have "(\<Sum>q\<in>UNIV. e q $ i * cnj (e q $ j)) = (column_matrix e ** adj (column_matrix e)) $ i $ j"
      by (simp add: matrix_matrix_mult_def column_matrix_def adj_def)
    ultimately show "(\<lambda>n. D n $ i $ j) \<longlonglongrightarrow> 0 $ i $ j" unfolding column_unitary[OF e] by (simp add: mat_def)
  qed
  define K where "K = ?C * (?C * (?d * (?d * 1)) * (?d * (?d * 1)))"
  have K: "0 \<le> K" unfolding K_def using cube_pos[where 'd = 'd] by simp
  have quad: "norm (D n) \<le> ?C * (norm (D n) * norm (D n)) + K * norm (E n)" for n
  proof -
    have "norm (U n ** E n ** adj (U n)) \<le> ?C * (norm (U n ** E n) * norm (adj (U n)))" by (rule norm_product_le)
    also have "\<dots> \<le> ?C * (?C * (norm (U n) * norm (E n)) * norm (adj (U n)))"
      using cube_pos[where 'd = 'd] by (intro mult_left_mono mult_right_mono norm_product_le) simp_all
    also have "\<dots> \<le> ?C * (?C * (?d * (?d * 1) * norm (E n)) * (?d * (?d * 1)))"
      using cube_pos[where 'd = 'd] nU by (intro mult_left_mono mult_mono mult_right_mono) simp_all
    also have "\<dots> = K * norm (E n)" unfolding K_def by (simp add: mult_ac)
    finally have 1: "norm (U n ** E n ** adj (U n)) \<le> K * norm (E n)" .
    have "norm (D n) \<le> norm (D n ** D n) + norm (U n ** E n ** adj (U n))" by (subst rec) (rule norm_triangle_ineq)
    thus ?thesis using 1 norm_product_le[of "D n" "D n"] by linarith
  qed
  have "(\<lambda>n. ?C * norm (D n)) \<longlonglongrightarrow> ?C * 0" by (intro tendsto_intros tendsto_norm_zero DL)
  hence "eventually (\<lambda>n. ?C * norm (D n) < 1 / 2) sequentially" by (rule order_tendstoD(2)) simp
  hence small: "eventually (\<lambda>n. norm (D n) \<le> 2 * K * norm (E n)) sequentially"
  proof eventually_elim
    case (elim n)
    have "?C * norm (D n) * norm (D n) \<le> 1 / 2 * norm (D n)" using elim by (intro mult_right_mono) simp_all
    thus ?case using quad[of n] by (simp add: mult.assoc)
  qed
  have EL: "(\<lambda>n. norm (E n) / s n) \<longlonglongrightarrow> 0"
  proof -
    have "(\<lambda>n. (1 / s n) *\<^sub>R E n) \<longlonglongrightarrow> 0"
    proof (rule vec_tendstoI, rule vec_tendstoI)
      fix p q
      have "((1 / s n) *\<^sub>R E n) $ p $ q = (if p = q then 0 else - (cinner (x n p) (x n q) / of_real (s n)))" for n
        by (simp add: E_def U_def column_gram mat_def unit scaleR_conv_of_real[of _ "_ :: complex"])
      moreover have "(\<lambda>n. if p = q then 0 else - (cinner (x n p) (x n q) / of_real (s n))) \<longlonglongrightarrow> 0"
        using tendsto_minus[OF off[of p q]] by (cases "p = q") simp_all
      ultimately show "(\<lambda>n. ((1 / s n) *\<^sub>R E n) $ p $ q) \<longlonglongrightarrow> 0 $ p $ q" by simp
    qed
    from tendsto_norm_zero[OF this] show ?thesis using s by (simp add: less_imp_le)
  qed
  have form: "cinner (u n) (v n) - (\<Sum>q\<in>UNIV. cinner (u n) (x n q) * cinner (x n q) (v n)) = cinner (u n) (D n *v v n)" for n
    unfolding D_def U_def by (simp add: matrix_vector_mult_diff_rdistrib column_expand cinner_diff)
  have "eventually (\<lambda>n. cmod (cinner (u n) (D n *v v n) / of_real (s n)) \<le> ?d * (?d * (2 * K)) * (norm (E n) / s n)) sequentially"
    using small
  proof eventually_elim
    case (elim n)
    have "norm (u n) * norm (D n) * norm (v n) \<le> 1 * norm (D n) * 1" using u[of n] v[of n] by (intro mult_mono) simp_all
    hence "norm (u n) * norm (D n) * norm (v n) \<le> 2 * K * norm (E n)" using elim by simp
    hence "?d * (?d * (norm (u n) * norm (D n) * norm (v n))) \<le> ?d * (?d * (2 * K * norm (E n)))" by (intro mult_left_mono) simp_all
    hence "cmod (cinner (u n) (D n *v v n)) \<le> ?d * (?d * (2 * K * norm (E n)))" using form_le_norm[of "u n" "D n" "v n"] by linarith
    hence "cmod (cinner (u n) (D n *v v n)) / s n \<le> ?d * (?d * (2 * K * norm (E n))) / s n" using s[of n] by (intro divide_right_mono) simp_all
    thus ?case using s[of n] by (simp add: norm_divide mult.assoc)
  qed
  moreover have "(\<lambda>n. ?d * (?d * (2 * K)) * (norm (E n) / s n)) \<longlonglongrightarrow> 0" using tendsto_mult_right_zero[OF EL] by blast
  ultimately show ?thesis unfolding form by (rule Lim_null_comparison)
qed

end
