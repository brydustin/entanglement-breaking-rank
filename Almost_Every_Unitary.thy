theory Almost_Every_Unitary
  imports Second_System Polynomial_Zero_Sets "HOL-Computational_Algebra.Polynomial"
begin

hide_const (open) eucl.det

section \<open>Almost every unitary changes the second operator system\<close>

text \<open>The Cayley transform $U=(I+K)(I-K)^{-1}$ maps the skew Hermitian matrices onto the unitary matrices without the
eigenvalue $-1$.  Every unitary matrix is such a matrix up to a phase.  We write $K=X-X^*$ with an arbitrary matrix $X$.\<close>

subsection \<open>The adjugate matrix\<close>

definition adjugate :: "complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'd ^ 'd" where
  "adjugate W = (\<chi> k l. det (\<chi> i j. if j = k then (if i = l then 1 else 0) else W $ i $ j))"

lemma mult_adjugate:
  fixes W :: "complex ^ 'd::finite ^ 'd"
  assumes d: "det W \<noteq> 0"
  shows "W ** adjugate W = mscale (det W) (mat 1)"
proof -
  have "W *v (\<chi> k. adjugate W $ k $ l) = det W *s axis l 1" for l
  proof -
    have a: "(axis l 1 :: complex ^ 'd) $ i = (if i = l then 1 else 0)" for i by (simp add: axis_def)
    define x where "x = (\<chi> k. det (\<chi> i j. if j = k then axis l 1 $ i else W $ i $ j) / det W)"
    have "W *v x = axis l 1" using cramer[OF d, of x "axis l 1"] by (simp add: x_def)
    moreover have "(\<chi> k. adjugate W $ k $ l) = det W *s x" unfolding x_def a using d by (simp add: adjugate_def vec_eq_iff)
    ultimately show ?thesis by (simp only: matrix_vector_scale)
  qed
  hence "(W *v (\<chi> k. adjugate W $ k $ l)) $ i = (det W *s axis l 1) $ i" for i l by simp
  thus ?thesis by (simp add: vec_eq_iff matrix_matrix_mult_def matrix_vector_mult_def axis_def mat_def)
qed

subsection \<open>The Cayley transform\<close>

definition cayley :: "complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'd ^ 'd" where
  "cayley K = mscale (1 / det (mat 1 - K)) ((mat 1 + K) ** adjugate (mat 1 - K))"

lemma cayley_eqI:
  fixes U K :: "complex ^ 'd::finite ^ 'd"
  assumes d: "det (mat 1 - K) \<noteq> 0" and U: "U ** (mat 1 - K) = mat 1 + K"
  shows "cayley K = U"
proof -
  have "(mat 1 + K) ** adjugate (mat 1 - K) = U ** ((mat 1 - K) ** adjugate (mat 1 - K))" unfolding U[symmetric] by (simp only: matrix_mul_assoc)
  also have "\<dots> = mscale (det (mat 1 - K)) U" unfolding mult_adjugate[OF d] mult_mscale by simp
  finally show ?thesis unfolding cayley_def using d by (simp add: vec_eq_iff)
qed

lemma skew_invertible:
  fixes K :: "complex ^ 'd::finite ^ 'd"
  assumes K: "adj K = - K"
  shows "det (mat 1 - K) \<noteq> 0"
proof -
  have "v = 0" if "(mat 1 - K) *v v = 0" for v
  proof -
    have v: "K *v v = v" using that by (simp add: matrix_vector_mult_diff_rdistrib)
    have "adj K *v v = - (K *v v)" unfolding K by (simp add: matrix_vector_mult_def vec_eq_iff sum_negf)
    hence a: "adj K *v v = - v" unfolding v .
    have m: "cinner v (- v) = - cinner v v" using cinner_diff(2)[of v 0 v] by simp
    have "cinner (adj (adj K) *v v) v = cinner v (adj K *v v)" by (rule cinner_adj_left)
    hence "cinner v v = - cinner v v" unfolding adj_adj v a m .
    hence "cinner v v = 0" by (simp add: complex_eq_iff)
    thus ?thesis by (simp add: cinner_self_zero)
  qed
  hence "invertible (mat 1 - K)" unfolding invertible_left_inverse matrix_left_invertible_ker by blast
  thus ?thesis by (simp add: invertible_det_nz)
qed

lemma unitary_cayley:
  fixes K :: "complex ^ 'd::finite ^ 'd"
  assumes K: "adj K = - K"
  shows "adj (cayley K) ** cayley K = mat 1"
proof -
  note d = skew_invertible[OF K]
  define R where "R = mscale (1 / det (mat 1 - K)) (adjugate (mat 1 - K))"
  have R: "(mat 1 - K) ** R = mat 1" unfolding R_def mult_mscale mult_adjugate[OF d] using d by (simp add: vec_eq_iff)
  have U: "cayley K = (mat 1 + K) ** R" by (simp add: cayley_def R_def mult_mscale)
  have a: "adj (mat 1 + K) = mat 1 - K" "adj (mat 1 - K) = mat 1 + K" by (simp_all add: adj_add adj_minus K)
  have c: "(mat 1 - K) ** (mat 1 + K) = (mat 1 + K) ** (mat 1 - K)" by (simp add: mult_diff mult_add)
  have "adj (cayley K) ** cayley K = adj R ** ((mat 1 - K) ** (mat 1 + K)) ** R" unfolding U adj_mult a by (simp only: matrix_mul_assoc)
  also have "\<dots> = adj R ** (mat 1 + K) ** ((mat 1 - K) ** R)" unfolding c by (simp only: matrix_mul_assoc)
  also have "\<dots> = mat 1"
  proof -
    have "adj R ** (mat 1 + K) = mat 1" using arg_cong[OF R, of adj] by (simp add: adj_mult a)
    thus ?thesis unfolding R by simp
  qed
  finally show ?thesis .
qed

lemma phase_without_eigenvalue:
  fixes U :: "complex ^ 'd::finite ^ 'd"
  shows "\<exists>c. cnj c * c = 1 \<and> det (mat 1 + mscale c U) \<noteq> 0"
proof -
  define P where "P = det (\<chi> i j. [:mat 1 $ i $ j, U $ i $ j:])"
  have P: "poly P c = det (mat 1 + mscale c U)" for c
    by (simp add: P_def matrix_det_def poly_sum poly_prod)
  have "poly P 0 = 1" unfolding P by (simp add: vec_eq_iff)
  hence "P \<noteq> 0" by auto
  hence "finite {c. poly P c = 0}" by (rule poly_roots_finite)
  moreover have "infinite (cis ` {0..1})"
  proof -
    have "inj_on cis {0..1}"
    proof (rule inj_onI)
      fix a b :: real assume ab: "a \<in> {0..1}" "b \<in> {0..1}" "cis a = cis b"
      hence c: "cos a = cos b" by (simp add: complex_eq_iff)
      have 0: "0 \<le> a" "0 \<le> b" "a \<le> 1" "b \<le> 1" using ab(1,2) by simp_all
      hence "a \<le> pi" "b \<le> pi" using pi_gt3 by linarith+
      thus "a = b" using cos_inj_pi[OF 0(1) _ 0(2) _ c] by blast
    qed
    thus ?thesis by (simp add: finite_image_iff infinite_Icc)
  qed
  ultimately obtain c where "c \<in> cis ` {0..1}" "poly P c \<noteq> 0" by (metis (mono_tags, lifting) finite_subset mem_Collect_eq subsetI)
  moreover have "cnj (cis t) * cis t = 1" for t by (simp add: cis_cnj cis_mult)
  ultimately show ?thesis unfolding P by blast
qed

lemma cayley_surjective:
  fixes U :: "complex ^ 'd::finite ^ 'd"
  assumes U: "adj U ** U = mat 1"
  shows "\<exists>X c. cnj c * c = 1 \<and> cayley (X - adj X) = mscale c U"
proof -
  obtain c where c: "cnj c * c = 1" "det (mat 1 + mscale c U) \<noteq> 0" using phase_without_eigenvalue by blast
  define W where "W = mscale c U"
  have W: "adj W ** W = mat 1" using c(1) U by (simp add: W_def mult_mscale vec_eq_iff mult.assoc[symmetric] mult.commute[of c])
  define R where "R = mscale (1 / det (mat 1 + W)) (adjugate (mat 1 + W))"
  have R: "(mat 1 + W) ** R = mat 1" unfolding R_def mult_mscale using c(2) mult_adjugate[of "mat 1 + W"] by (simp add: W_def vec_eq_iff)
  hence R': "R ** (mat 1 + W) = mat 1" by (simp only: matrix_left_right_inverse)
  define K where "K = (W - mat 1) ** R"
  have KW: "K ** (mat 1 + W) = W - mat 1" unfolding K_def matrix_mul_assoc[symmetric] R' by simp
  have KW': "(mat 1 + adj W) ** adj K = adj W - mat 1"
    using arg_cong[OF KW, of adj] by (simp add: adj_mult adj_add adj_minus)
  have "(mat 1 + adj W) ** (adj K + K) ** (mat 1 + W) = 0"
  proof -
    have "(mat 1 + adj W) ** (adj K + K) ** (mat 1 + W) = ((mat 1 + adj W) ** adj K) ** (mat 1 + W) + (mat 1 + adj W) ** (K ** (mat 1 + W))"
      by (simp only: mult_add matrix_mul_assoc add_ac)
    also have "\<dots> = (adj W - mat 1) ** (mat 1 + W) + (mat 1 + adj W) ** (W - mat 1)" unfolding KW KW' ..
    also have "\<dots> = 0" by (simp add: mult_add mult_diff W)
    finally show ?thesis .
  qed
  hence "adj R ** ((mat 1 + adj W) ** (adj K + K) ** (mat 1 + W)) ** R = 0" by simp
  hence "(adj R ** (mat 1 + adj W)) ** (adj K + K) ** ((mat 1 + W) ** R) = 0" by (simp only: matrix_mul_assoc)
  moreover have "adj R ** (mat 1 + adj W) = mat 1" using arg_cong[OF R, of adj] by (simp add: adj_mult adj_add)
  ultimately have "adj K + K = 0" unfolding R by simp
  hence K: "adj K = - K" by (simp add: eq_neg_iff_add_eq_0)
  have "W ** (mat 1 - K) = mat 1 + K"
  proof -
    have 1: "mat 1 - K = mscale 2 R" and 2: "mat 1 + K = mscale 2 (W ** R)"
    proof -
      have "R + W ** R = mat 1" using R by (simp add: mult_add)
      moreover have "K = W ** R - R" by (simp add: K_def mult_diff)
      ultimately have "mat 1 - K = R + R" "mat 1 + K = W ** R + W ** R" by (simp_all add: algebra_simps flip: \<open>R + W ** R = mat 1\<close>)
      thus "mat 1 - K = mscale 2 R" "mat 1 + K = mscale 2 (W ** R)" by (simp_all add: vec_eq_iff)
    qed
    show ?thesis unfolding 1 2 mult_mscale ..
  qed
  from cayley_eqI[OF skew_invertible[OF K] this] have "cayley K = W" .
  moreover have "mscale (1 / 2) K - adj (mscale (1 / 2) K) = K" unfolding mult_mscale K by (simp add: vec_eq_iff)
  ultimately show ?thesis using c(1) unfolding W_def by metis
qed

subsection \<open>The exceptional set\<close>

definition matrix_polynomial :: "('a::euclidean_space \<Rightarrow> complex ^ 'n::finite ^ 'm::finite) \<Rightarrow> bool" where
  "matrix_polynomial F \<longleftrightarrow> (\<forall>i j. complex_polynomial (\<lambda>x. F x $ i $ j))"

lemma matrix_polynomial_intros:
  fixes F G :: "'a::euclidean_space \<Rightarrow> complex ^ 'd::finite ^ 'd"
  shows "matrix_polynomial (\<lambda>x. C :: complex ^ 'd ^ 'd)"
    "matrix_polynomial F \<Longrightarrow> matrix_polynomial G \<Longrightarrow> matrix_polynomial (\<lambda>x. F x + G x)"
    "matrix_polynomial F \<Longrightarrow> matrix_polynomial G \<Longrightarrow> matrix_polynomial (\<lambda>x. F x - G x)"
    "matrix_polynomial F \<Longrightarrow> matrix_polynomial G \<Longrightarrow> matrix_polynomial (\<lambda>x. F x ** G x)"
    "matrix_polynomial F \<Longrightarrow> matrix_polynomial (\<lambda>x. adj (F x))"
  by (simp_all add: matrix_polynomial_def complex_polynomial_intros complex_polynomial_sum matrix_matrix_mult_def adj_def)

lemma complex_polynomial_det: "matrix_polynomial F \<Longrightarrow> complex_polynomial (\<lambda>x. det (F x))" for F :: "'a::euclidean_space \<Rightarrow> complex ^ 'd::finite ^ 'd"
  unfolding matrix_det_def matrix_polynomial_def by (intro complex_polynomial_sum complex_polynomial_intros complex_polynomial_prod) blast

lemma matrix_polynomial_adjugate: "matrix_polynomial F \<Longrightarrow> matrix_polynomial (\<lambda>x. adjugate (F x))" for F :: "'a::euclidean_space \<Rightarrow> complex ^ 'd::finite ^ 'd"
  unfolding adjugate_def matrix_polynomial_def[of "\<lambda>x. \<chi> k l. _ x k l"] vec_lambda_beta
proof (intro allI complex_polynomial_det)
  fix k l
  assume "matrix_polynomial F"
  thus "matrix_polynomial (\<lambda>x. \<chi> i j. if j = k then if i = l then 1 else 0 else F x $ i $ j)"
    unfolding matrix_polynomial_def vec_lambda_beta
  proof (intro allI)
    fix i j assume h: "\<forall>i j. complex_polynomial (\<lambda>x. F x $ i $ j)"
    show "complex_polynomial (\<lambda>x. if j = k then if i = l then 1 else 0 else F x $ i $ j)"
      using h by (cases "j = k"; cases "i = l") (simp_all add: complex_polynomial_intros)
  qed
qed

theorem almost_every_unitary_changes_second_system:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A" and ne: "power_system A 1 \<noteq> mspace.span {mat 1}" and two: "power_system A 2 \<noteq> UNIV"
  shows "negligible {X. \<not> (adj (cayley (X - adj X)) ** cayley (X - adj X) = mat 1 \<and>
    power_system (\<lambda>i. cayley (X - adj X) ** A i) 1 = power_system A 1 \<and>
    power_system (\<lambda>i. cayley (X - adj X) ** A i) 2 \<noteq> power_system A 2)}" (is "negligible ?E")
proof -
  have sk: "adj (X - adj X) = - (X - adj X)" for X :: "complex ^ 'd ^ 'd" by (simp add: adj_minus)
  note uc = unitary_cayley[OF sk]
  let ?T = "power_system A 2"
  obtain U where U: "adj U ** U = mat 1" "\<not> power_system (\<lambda>i. U ** A i) 2 \<subseteq> ?T" using second_system_changes[OF assms] by blast
  obtain X0 c where X0: "cnj c * c = 1" "cayley (X0 - adj X0) = mscale c U" using cayley_surjective[OF U(1)] by blast
  have "\<exists>i j S. S \<in> power_system A 1 \<and> adj (U ** A i) ** S ** (U ** A j) \<notin> ?T"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "adj (U ** A i) ** S ** (U ** A j) \<in> ?T" if "S \<in> power_system A 1" for i j S using that by blast
    hence "power_system (\<lambda>i. U ** A i) (Suc 1) \<subseteq> ?T"
      unfolding power_system.simps(2) operator_system_after_unitary[OF U(1)] by (intro mspace.span_minimal subspace_power_system) blast
    thus False using U(2) unfolding numeral_2_eq_2 One_nat_def by blast
  qed
  then obtain i j M where M: "M \<in> power_system A 1" "adj (U ** A i) ** M ** (U ** A j) \<notin> perp (perp ?T)"
    unfolding perp_perp[OF subspace_power_system] by blast
  then obtain Z where Z: "Z \<in> perp ?T" "hs Z (adj (U ** A i) ** M ** (U ** A j)) \<noteq> 0" unfolding perp_def[of "perp ?T"] by blast
  define N where "N X = (mat 1 + (X - adj X)) ** adjugate (mat 1 - (X - adj X))" for X :: "complex ^ 'd ^ 'd"
  define f where "f X = hs Z (adj (N X ** A i) ** M ** (N X ** A j))" for X
  have cN: "cayley (X - adj X) = mscale (1 / det (mat 1 - (X - adj X))) (N X)" for X by (simp add: cayley_def N_def)
  have fc: "hs Z (adj (cayley (X - adj X) ** A i) ** M ** (cayley (X - adj X) ** A j)) = of_real ((cmod (1 / det (mat 1 - (X - adj X))))\<^sup>2) * f X" for X
  proof -
    have h: "hs Z (mscale a B) = a * hs Z B" for a and B :: "complex ^ 'd ^ 'd" by (simp add: hs_mscale)
    show ?thesis unfolding cN f_def mult_mscale h complex_norm_square by (simp only: mult_ac)
  qed
  have "complex_polynomial f"
  proof -
    have X: "matrix_polynomial (\<lambda>X :: complex ^ 'd ^ 'd. X)" by (simp add: matrix_polynomial_def complex_polynomial_entry)
    have "matrix_polynomial N" unfolding N_def by (intro matrix_polynomial_intros matrix_polynomial_adjugate X)
    hence "matrix_polynomial (\<lambda>X. adj (N X ** A i) ** M ** (N X ** A j))" by (intro matrix_polynomial_intros)
    thus ?thesis unfolding f_def hs_def matrix_polynomial_def by (intro complex_polynomial_sum complex_polynomial_intros) blast
  qed
  moreover have "f X0 \<noteq> 0"
  proof
    assume "f X0 = 0"
    hence "hs Z (adj (mscale c U ** A i) ** M ** (mscale c U ** A j)) = 0" using fc[of X0] unfolding X0(2) by simp
    hence "(cnj c * c) * hs Z (adj (U ** A i) ** M ** (U ** A j)) = 0" unfolding mult_mscale hs_mscale by (simp add: mult_ac)
    thus False using Z(2) X0(1) by simp
  qed
  ultimately have "negligible {X. f X = 0}" by (rule negligible_complex_polynomial_zeros)
  moreover have "?E \<subseteq> {X. f X = 0}"
  proof
    fix X assume "X \<in> ?E"
    hence e: "power_system (\<lambda>i. cayley (X - adj X) ** A i) 2 = ?T" using uc operator_system_after_unitary[OF uc] by blast
    have "M \<in> power_system (\<lambda>i. cayley (X - adj X) ** A i) 1" using M(1) unfolding operator_system_after_unitary[OF uc] .
    from power_system_sandwich[OF this, of i j] have "adj (cayley (X - adj X) ** A i) ** M ** (cayley (X - adj X) ** A j) \<in> ?T"
      unfolding e[symmetric] by (simp only: numeral_2_eq_2 One_nat_def)
    hence "hs (adj (cayley (X - adj X) ** A i) ** M ** (cayley (X - adj X) ** A j)) Z = 0" using Z(1) by (simp add: perp_def)
    hence "hs Z (adj (cayley (X - adj X) ** A i) ** M ** (cayley (X - adj X) ** A j)) = 0" by (subst hs_commute) simp
    hence "f X = 0" unfolding fc using skew_invertible[OF sk, of X] by simp
    thus "X \<in> {X. f X = 0}" by simp
  qed
  ultimately show ?thesis by (rule negligible_subset)
qed

end
