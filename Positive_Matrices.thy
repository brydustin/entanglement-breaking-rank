theory Positive_Matrices
  imports Qubit_Classification
begin

section \<open>Positive semidefinite matrices\<close>

hide_const (open) P Q R T

definition positive_matrix :: "complex ^ 'd::finite ^ 'd \<Rightarrow> bool" where
  "positive_matrix M \<longleftrightarrow> adj M = M \<and> (\<forall>v. Re (cinner v (M *v v)) \<ge> 0)"

lemma cinner_hermitian: "adj M = M \<Longrightarrow> cinner v (M *v w) = cinner (M *v v) w" for M :: "complex ^ 'd::finite ^ 'd"
  using cinner_adj_left[of M v w] by simp

lemma hermitian_form_real: "adj M = M \<Longrightarrow> cinner v (M *v v) = of_real (Re (cinner v (M *v v)))" for M :: "complex ^ 'd::finite ^ 'd"
  using cinner_hermitian[of M v v] cinner_commute[of v "M *v v"] by (simp add: complex_eq_iff)

lemma positive_cauchy_schwarz:
  fixes M :: "complex ^ 'd::finite ^ 'd"
  assumes M: "positive_matrix M"
  shows "(cmod (cinner x (M *v y)))\<^sup>2 \<le> Re (cinner x (M *v x)) * Re (cinner y (M *v y))"
proof -
  let ?a = "Re (cinner x (M *v x))" and ?c = "Re (cinner y (M *v y))" and ?q = "cinner x (M *v y)"
  have h: "adj M = M" and pos: "\<And>v. Re (cinner v (M *v v)) \<ge> 0" using M by (simp_all add: positive_matrix_def)
  have f: "cinner y (M *v x) = cnj ?q" unfolding cinner_hermitian[OF h, of x y] by (rule cinner_commute)
  have t: "0 \<le> ?a + 2 * Re (t * ?q) + (cmod t)\<^sup>2 * ?c" for t
  proof -
    have "cinner (x + t *s y) (M *v (x + t *s y)) = cinner x (M *v x) + t * ?q + cnj (t * ?q) + (cnj t * t) * cinner y (M *v y)"
      unfolding matrix_vector_right_distrib matrix_vector_scale cinner_plus cinner_scale_left cinner_scale_right f by (simp add: algebra_simps)
    moreover have "cnj t * t = of_real ((cmod t)\<^sup>2)" unfolding complex_norm_square by (rule mult.commute)
    ultimately have "Re (cinner (x + t *s y) (M *v (x + t *s y))) = ?a + 2 * Re (t * ?q) + (cmod t)\<^sup>2 * ?c" by simp
    thus ?thesis using pos[of "x + t *s y"] by simp
  qed
  have qq: "Re (- of_real s * cnj ?q * ?q) = - s * (cmod ?q)\<^sup>2" for s
  proof -
    have "- of_real s * cnj ?q * ?q = of_real (- s * (cmod ?q)\<^sup>2)" using complex_norm_square[of ?q] by (simp add: mult_ac)
    thus ?thesis by (metis Re_complex_of_real)
  qed
  have nn: "(cmod (- of_real s * cnj ?q))\<^sup>2 = s\<^sup>2 * (cmod ?q)\<^sup>2" for s by (simp add: norm_mult power_mult_distrib)
  have s: "0 \<le> ?a - 2 * s * (cmod ?q)\<^sup>2 + s\<^sup>2 * (cmod ?q)\<^sup>2 * ?c" for s using t[of "- of_real s * cnj ?q"] unfolding qq nn by simp
  show ?thesis
  proof (cases "?c = 0")
    case True
    have "(cmod ?q)\<^sup>2 = 0"
    proof (rule ccontr)
      assume n: "(cmod ?q)\<^sup>2 \<noteq> 0"
      have "0 \<le> ?a - 2 * ((?a + 1) / (cmod ?q)\<^sup>2) * (cmod ?q)\<^sup>2" using s[of "(?a + 1) / (cmod ?q)\<^sup>2"] True by simp
      hence "0 \<le> ?a - 2 * (?a + 1)" using n by simp
      moreover have "0 \<le> a - 2 * (a + 1) \<Longrightarrow> 0 \<le> a \<Longrightarrow> False" for a :: real by (simp add: algebra_simps)
      ultimately show False using pos[of x] by blast
    qed
    thus ?thesis using True by simp
  next
    case False
    hence c: "?c > 0" using pos[of y] by linarith
    have "0 \<le> ?a - 2 * (1 / ?c) * (cmod ?q)\<^sup>2 + (1 / ?c)\<^sup>2 * (cmod ?q)\<^sup>2 * ?c" by (rule s)
    also have "\<dots> = ?a - (cmod ?q)\<^sup>2 / ?c" using c by (simp add: power2_eq_square field_simps)
    finally show ?thesis using c by (simp add: field_simps)
  qed
qed

lemma axis_entry: "cinner (axis k 1) v = v $ k" "M *v axis k 1 = (\<chi> i. M $ i $ k)" for v :: "complex ^ 'd::finite" and M :: "complex ^ 'd ^ 'd"
proof -
  have "(\<Sum>i\<in>UNIV. cnj (axis k 1 $ i) * v $ i) = (\<Sum>i\<in>UNIV. if i = k then v $ i else 0)" by (intro sum.cong refl) (simp add: axis_def)
  thus "cinner (axis k 1) v = v $ k" by (simp add: cinner_def)
  have "(\<Sum>j\<in>UNIV. M $ i $ j * axis k 1 $ j) = (\<Sum>j\<in>UNIV. if j = k then M $ i $ j else 0)" for i by (intro sum.cong refl) (simp add: axis_def)
  thus "M *v axis k 1 = (\<chi> i. M $ i $ k)" by (simp add: matrix_vector_mult_def)
qed

text \<open>A positive matrix is a sum of rank-one matrices, one for each coordinate.\<close>

lemma positive_peel:
  fixes M :: "complex ^ 'd::finite ^ 'd"
  assumes M: "positive_matrix M"
  shows "\<exists>w. positive_matrix (M - outer w w) \<and> (M - outer w w) *v axis k 1 = 0 \<and> (\<forall>j. M *v axis j 1 = 0 \<longrightarrow> (M - outer w w) *v axis j 1 = 0)"
proof -
  have h: "adj M = M" and pos: "\<And>v. Re (cinner v (M *v v)) \<ge> 0" using M by (simp_all add: positive_matrix_def)
  let ?e = "axis k 1 :: complex ^ 'd" and ?c = "Re (cinner (axis k 1) (M *v axis k 1))"
  show ?thesis
  proof (cases "?c = 0")
    case True
    have "cinner x (M *v ?e) = 0" for x using positive_cauchy_schwarz[OF M, of x ?e] True by simp
    hence "M *v ?e = 0" using cinner_self_zero by blast
    thus ?thesis using M by (intro exI[of _ 0]) (simp add: outer_zero)
  next
    case False
    hence c: "?c > 0" using pos[of ?e] by linarith
    define w where "w = (1 / sqrt ?c) *\<^sub>R (M *v ?e)"
    have ww: "outer w w *v v = of_real (1 / ?c) *s (cinner (M *v ?e) v *s (M *v ?e))" for v
    proof -
      have "complex_of_real (1 / sqrt ?c) * of_real (1 / sqrt ?c) = of_real (1 / ?c)" using c unfolding of_real_mult[symmetric] by simp
      moreover have "outer w w *v v = (of_real (1 / sqrt ?c) * of_real (1 / sqrt ?c)) *s (cinner (M *v ?e) v *s (M *v ?e))"
        unfolding cinner_outer w_def cinner_scaled by (simp add: vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"])
      ultimately show ?thesis by simp
    qed
    have "positive_matrix (M - outer w w)"
      unfolding positive_matrix_def
    proof (intro conjI allI)
      show "adj (M - outer w w) = M - outer w w"
      proof -
        have "adj (M - outer w w) = adj M - adj (outer w w)" by (simp add: adj_def vec_eq_iff)
        thus ?thesis by (simp add: h adj_outer)
      qed
      fix v
      have "cinner v (outer w w *v v) = of_real (1 / ?c) * (cinner (M *v ?e) v * cinner v (M *v ?e))" unfolding ww cinner_scale_right ..
      also have "\<dots> = of_real ((cmod (cinner v (M *v ?e)))\<^sup>2 / ?c)" using cinner_mult_flip[of v "M *v ?e"] by (simp add: mult.commute)
      finally have "cinner v ((M - outer w w) *v v) = cinner v (M *v v) - of_real ((cmod (cinner v (M *v ?e)))\<^sup>2 / ?c)"
        by (simp add: matrix_vector_mult_diff_rdistrib cinner_diff)
      moreover have "(cmod (cinner v (M *v ?e)))\<^sup>2 / ?c \<le> Re (cinner v (M *v v))"
        using positive_cauchy_schwarz[OF M, of v ?e] c by (simp add: field_simps)
      ultimately show "0 \<le> Re (cinner v ((M - outer w w) *v v))" by simp
    qed
    moreover have "(M - outer w w) *v ?e = 0"
    proof -
      have "cinner (M *v ?e) ?e = of_real ?c" using cinner_hermitian[OF h, of ?e ?e] hermitian_form_real[OF h, of ?e] by simp
      hence "outer w w *v ?e = M *v ?e" unfolding ww using c by (simp add: vec_eq_iff)
      thus ?thesis by (simp add: matrix_vector_mult_diff_rdistrib)
    qed
    moreover have "(M - outer w w) *v axis j 1 = 0" if j: "M *v axis j 1 = 0" for j
    proof -
      have "cinner (M *v ?e) (axis j 1) = 0" using cinner_hermitian[OF h, of ?e "axis j 1"] j by simp
      thus ?thesis unfolding matrix_vector_mult_diff_rdistrib ww j by (simp add: vec_eq_iff)
    qed
    ultimately show ?thesis by blast
  qed
qed

theorem positive_factorization:
  fixes M :: "complex ^ 'd::finite ^ 'd"
  assumes M: "positive_matrix M"
  shows "\<exists>B :: complex ^ 'd ^ 'd. M = adj B ** B"
proof -
  have "finite J \<Longrightarrow> \<exists>w. positive_matrix (M - (\<Sum>j\<in>J. outer (w j) (w j))) \<and> (\<forall>j\<in>J. (M - (\<Sum>j\<in>J. outer (w j) (w j))) *v axis j 1 = 0)" for J :: "'d set"
  proof (induction J rule: finite_induct)
    case empty show ?case using M by simp
  next
    case (insert k J)
    then obtain w where w: "positive_matrix (M - (\<Sum>j\<in>J. outer (w j) (w j)))" "\<forall>j\<in>J. (M - (\<Sum>j\<in>J. outer (w j) (w j))) *v axis j 1 = 0" by blast
    let ?N = "M - (\<Sum>j\<in>J. outer (w j) (w j))"
    obtain u where u: "positive_matrix (?N - outer u u)" "(?N - outer u u) *v axis k 1 = 0" "\<forall>j. ?N *v axis j 1 = 0 \<longrightarrow> (?N - outer u u) *v axis j 1 = 0"
      using positive_peel[OF w(1), of k] by blast
    define w' where "w' = w(k := u)"
    have "(\<Sum>j\<in>J. outer (w' j) (w' j)) = (\<Sum>j\<in>J. outer (w j) (w j))" using insert(2) by (intro sum.cong) (auto simp: w'_def)
    moreover have "w' k = u" by (simp add: w'_def)
    ultimately have e: "M - (\<Sum>j\<in>insert k J. outer (w' j) (w' j)) = ?N - outer u u" using insert(1,2) by (simp add: algebra_simps)
    have "\<forall>j\<in>insert k J. (?N - outer u u) *v axis j 1 = 0" using u(2,3) w(2) by blast
    thus ?case using u(1) unfolding e[symmetric] by blast
  qed
  from this[OF finite_class.finite_UNIV] obtain w :: "'d \<Rightarrow> complex ^ 'd" where w: "\<forall>j\<in>UNIV. (M - (\<Sum>j\<in>UNIV. outer (w j) (w j))) *v axis j 1 = 0" by blast
  have "M $ i $ j = (\<Sum>j\<in>UNIV. outer (w j) (w j)) $ i $ j" for i j
    using arg_cong[OF bspec[OF w UNIV_I, of j], of "\<lambda>v. v $ i"] unfolding axis_entry(2) by simp
  moreover have "(adj (\<chi> k j. cnj (w k $ j)) ** (\<chi> k j. cnj (w k $ j))) $ i $ j = (\<Sum>j\<in>UNIV. outer (w j) (w j)) $ i $ j" for i j
    by (simp add: matrix_matrix_mult_def adj_def outer_def)
  ultimately have "M = adj (\<chi> k j. cnj (w k $ j)) ** (\<chi> k j. cnj (w k $ j))" by (simp add: vec_eq_iff)
  thus ?thesis by blast
qed

end
