theory All_Channels
  imports Positive_Matrices
begin

section \<open>All channels with a given operator system\<close>

text \<open>A family $P_{ij}$ of $d\times d$ matrices is a positive semidefinite block matrix if $P_{ij}^*=P_{ji}$ and
$\sum_{ij}\langle v_i,P_{ij}v_j\rangle\ge0$ for all vectors $v_i$.\<close>

definition positive_blocks :: "('k::finite \<Rightarrow> 'k \<Rightarrow> complex ^ 'd::finite ^ 'd) \<Rightarrow> bool" where
  "positive_blocks P \<longleftrightarrow> (\<forall>i j. adj (P i j) = P j i) \<and> (\<forall>v. Re (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cinner (v i) (P i j *v v j)) \<ge> 0)"

definition block_matrix :: "('k::finite \<Rightarrow> 'k \<Rightarrow> complex ^ 'd::finite ^ 'd) \<Rightarrow> complex ^ ('k \<times> 'd) ^ ('k \<times> 'd)" where
  "block_matrix P = (\<chi> p q. P (fst p) (fst q) $ snd p $ snd q)"

lemma sum_over_pairs: "(\<Sum>p\<in>UNIV. f p) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. f (i, j))" for f :: "'i::finite \<times> 'j::finite \<Rightarrow> 'a::comm_monoid_add"
  by (simp add: sum.cartesian_product flip: UNIV_Times_UNIV)

lemma block_form:
  fixes P :: "'k::finite \<Rightarrow> 'k \<Rightarrow> complex ^ 'd::finite ^ 'd"
  shows "cinner v (block_matrix P *v v) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cinner (\<chi> x. v $ (i, x)) (P i j *v (\<chi> x. v $ (j, x))))"
proof -
  have "cinner v (block_matrix P *v v) = (\<Sum>i\<in>UNIV. \<Sum>x\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>y\<in>UNIV. cnj (v $ (i, x)) * (P i j $ x $ y * v $ (j, y)))"
    unfolding cinner_def matrix_vector_mult_def block_matrix_def vec_lambda_beta sum_over_pairs fst_conv snd_conv sum_distrib_left ..
  also have "\<dots> = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. cnj (v $ (i, x)) * (P i j $ x $ y * v $ (j, y)))"
    by (rule sum.cong[OF refl], rule sum.swap)
  finally show ?thesis unfolding cinner_def matrix_vector_mult_def vec_lambda_beta sum_distrib_left .
qed

lemma positive_block_matrix: "positive_blocks P \<Longrightarrow> positive_matrix (block_matrix P)"
  unfolding positive_matrix_def block_form
proof (intro conjI allI)
  assume P: "positive_blocks P"
  hence "adj (P j i) = P i j" for i j unfolding positive_blocks_def by blast
  hence "adj (P j i) $ x $ y = P i j $ x $ y" for i j x y by simp
  hence "cnj (P j i $ y $ x) = P i j $ x $ y" for i j x y by (simp add: adj_def)
  thus "adj (block_matrix P) = block_matrix P" by (simp add: adj_def block_matrix_def vec_eq_iff)
  show "0 \<le> Re (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cinner (\<chi> x. v $ (i, x)) (P i j *v (\<chi> x. v $ (j, x))))" for v
  proof -
    have "\<forall>v. Re (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cinner (v i) (P i j *v v j)) \<ge> 0" using P by (simp add: positive_blocks_def)
    from spec[OF this, of "\<lambda>i. \<chi> x. v $ (i, x)"] show ?thesis .
  qed
qed

text \<open>Every positive block matrix with diagonal sum $I$ comes from a channel, which is unique up to an isometry.\<close>

lemma cinner_through_product:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite"
  shows "cinner u ((adj (A i) ** A j) *v w) = cinner (A i *v u) (A j *v w)"
proof -
  have "cinner u ((adj (A i) ** A j) *v w) = (\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. cnj (u $ x) * (cnj (A i $ y $ x) * (A j *v w) $ y))"
  proof -
    have "(adj (A i) *v t) $ x = (\<Sum>y\<in>UNIV. cnj (A i $ y $ x) * t $ y)" for t x by (simp add: matrix_vector_mult_def adj_def)
    thus ?thesis unfolding cinner_def matrix_vector_mul_assoc[symmetric] by (simp only: sum_distrib_left)
  qed
  also have "\<dots> = (\<Sum>y\<in>UNIV. \<Sum>x\<in>UNIV. cnj (u $ x) * (cnj (A i $ y $ x) * (A j *v w) $ y))" by (rule sum.swap)
  also have "\<dots> = cinner (A i *v u) (A j *v w)"
    unfolding cinner_def by (rule sum.cong[OF refl]) (simp add: matrix_vector_mult_def[of "A i"] sum_distrib_left sum_distrib_right mult_ac)
  finally show ?thesis .
qed

lemma block_form_of_products:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite"
  shows "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cinner (v i) ((adj (A i) ** A j) *v v j)) = cinner (\<Sum>i\<in>UNIV. A i *v v i) (\<Sum>i\<in>UNIV. A i *v v i)"
proof -
  have l: "cinner (\<Sum>i\<in>I. f i) z = (\<Sum>i\<in>I. cinner (f i) z)" and r: "cinner z (\<Sum>i\<in>I. f i) = (\<Sum>i\<in>I. cinner z (f i))" for I and f :: "'k \<Rightarrow> complex ^ 'r" and z
    by (induction I rule: infinite_finite_induct) (simp_all add: cinner_plus)
  show ?thesis unfolding cinner_through_product l r by (rule sum.swap)
qed

lemma blocks_of_channel:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite"
  assumes "channel A"
  shows "positive_blocks (\<lambda>i j. adj (A i) ** A j)" "(\<Sum>i\<in>UNIV. adj (A i) ** A i) = mat 1"
proof -
  show "(\<Sum>i\<in>UNIV. adj (A i) ** A i) = mat 1" using assms by (simp add: channel_def)
  show "positive_blocks (\<lambda>i j. adj (A i) ** A j)"
    unfolding positive_blocks_def block_form_of_products by (simp add: adj_mult cinner_self norm_sq_nonneg)
qed

theorem channel_of_blocks:
  fixes P :: "'k::finite \<Rightarrow> 'k \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes P: "positive_blocks P" and one: "(\<Sum>i\<in>UNIV. P i i) = mat 1"
  shows "\<exists>A :: 'k \<Rightarrow> complex ^ 'd ^ ('k \<times> 'd). channel A \<and> (\<forall>i j. adj (A i) ** A j = P i j) \<and> operator_system A = mspace.span {P i j |i j. True}"
proof -
  obtain B :: "complex ^ ('k \<times> 'd) ^ ('k \<times> 'd)" where B: "block_matrix P = adj B ** B" using positive_factorization[OF positive_block_matrix[OF P]] by blast
  define A :: "'k \<Rightarrow> complex ^ 'd ^ ('k \<times> 'd)" where "A i = (\<chi> p x. B $ p $ (i, x))" for i
  have e: "adj (A i) ** A j = P i j" for i j
  proof -
    have "(adj (A i) ** A j) $ x $ y = P i j $ x $ y" for x y
      using arg_cong[OF B, of "\<lambda>M. M $ (i, x) $ (j, y)"] by (simp add: A_def block_matrix_def matrix_matrix_mult_def adj_def)
    thus ?thesis by (simp add: vec_eq_iff)
  qed
  have c: "channel A" using one by (simp add: channel_def e)
  have r: "range (products A) = {P i j |i j. True}"
  proof -
    have p: "products A (i, j) = P i j" for i j by (simp add: products_def e)
    show ?thesis
    proof (intro equalityI subsetI)
      fix X assume "X \<in> range (products A)"
      then obtain i j where "X = products A (i, j)" by (metis rangeE surj_pair)
      thus "X \<in> {P i j |i j. True}" unfolding p by blast
    next
      fix X assume "X \<in> {P i j |i j. True}"
      then obtain i j where "X = products A (i, j)" unfolding p by blast
      thus "X \<in> range (products A)" by (simp only: rangeI)
    qed
  qed
  have "operator_system A = mspace.span {P i j |i j. True}" unfolding operator_system_def r ..
  thus ?thesis using c e by (intro exI[of _ A] conjI allI)
qed

theorem channels_with_equal_blocks:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite" and B :: "'k \<Rightarrow> complex ^ 'd ^ 's::finite"
  assumes e: "\<And>i j. adj (A i) ** A j = adj (B i) ** B j"
  shows "\<exists>W :: complex ^ 'r ^ 's. (\<forall>i. W ** A i = B i) \<and>
    (\<forall>u\<in>vec.span (\<Union>i. range (\<lambda>v. A i *v v)). \<forall>w\<in>vec.span (\<Union>i. range (\<lambda>v. A i *v v)). cinner (W *v u) (W *v w) = cinner u w)"
proof -
  define x y where "x p = column (snd p) (A (fst p))" and "y p = column (snd p) (B (fst p))" for p :: "'k \<times> 'd"
  have "cinner (x p) (x q) = (adj (A (fst p)) ** A (fst q)) $ snd p $ snd q" "cinner (y p) (y q) = (adj (B (fst p)) ** B (fst q)) $ snd p $ snd q" for p q
    by (simp_all add: x_def y_def cinner_def column_def matrix_matrix_mult_def adj_def)
  hence "cinner (y p) (y q) = cinner (x p) (x q)" for p q by (simp add: e)
  from equal_gram_matrices[of y x, OF this] obtain W :: "complex ^ 'r ^ 's" where W: "\<And>p. W *v x p = y p"
    and iso: "\<And>u v. u \<in> vec.span (range x) \<Longrightarrow> v \<in> vec.span (range x) \<Longrightarrow> cinner (W *v u) (W *v v) = cinner u v" by blast
  have "W ** A i = B i" for i
  proof -
    have "(W ** A i) $ r $ j = B i $ r $ j" for r j
      using arg_cong[OF W[of "(i, j)"], of "\<lambda>v. v $ r"] by (simp add: x_def y_def column_def matrix_matrix_mult_def matrix_vector_mult_def)
    thus ?thesis by (simp add: vec_eq_iff)
  qed
  moreover have "vec.span (\<Union>i. range (\<lambda>v. A i *v v)) \<subseteq> vec.span (range x)"
  proof (intro vec.span_minimal vec.subspace_span subsetI)
    fix u assume "u \<in> (\<Union>i. range (\<lambda>v. A i *v v))"
    then obtain i v where "u = A i *v v" by blast
    hence "u = (\<Sum>j\<in>UNIV. v $ j *s x (i, j))" by (simp add: matrix_vector_mult_def x_def column_def vec_eq_iff mult.commute)
    thus "u \<in> vec.span (range x)" by (simp add: vec.span_sum vec.span_scale vec.span_base)
  qed
  ultimately show ?thesis using iso by blast
qed

end
