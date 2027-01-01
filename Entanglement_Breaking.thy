theory Entanglement_Breaking
  imports Rank_One_Relations Isometry_Pairs
begin

section \<open>The entanglement breaking rank\<close>

text \<open>A map $\Phi$ on $M_d$ is entanglement breaking if and only if $\Phi(X)=\sum_kR_kXR_k^*$ with matrices
$R_k=xy^*$ of rank one.  The theory \<open>Separable_Outputs\<close> proves this equivalence.  The least number of terms is the entanglement breaking rank.  Zero vectors
are allowed.  They do not change the least number, and a map that has such a list of length $m$ has
one of every length $n\ge m$.\<close>

definition outer :: "complex ^ 'd \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd ^ 'd" where
  "outer x y = (\<chi> i j. x $ i * cnj (y $ j))"

definition rank_one_kraus ::
    "(complex ^ 'd ^ 'd \<Rightarrow> complex ^ 'd ^ 'd) \<Rightarrow> (complex ^ 'd ^ 'd) list \<Rightarrow> bool" where
  "rank_one_kraus \<Phi> Rs \<longleftrightarrow> (\<forall>R\<in>set Rs. \<exists>x y. R = outer x y) \<and>
     (\<forall>X. \<Phi> X = (\<Sum>R\<leftarrow>Rs. R ** X ** adj R))"

definition entanglement_breaking_rank :: "(complex ^ 'd ^ 'd \<Rightarrow> complex ^ 'd ^ 'd) \<Rightarrow> nat" where
  "entanglement_breaking_rank \<Phi> = (LEAST n. \<exists>Rs. length Rs = n \<and> rank_one_kraus \<Phi> Rs)"

text \<open>The maps $\Phi_t(X)=\mathrm{Tr}(X)I+tX$.\<close>

definition depolarizing_map :: "real \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> complex ^ 'd ^ 'd" where
  "depolarizing_map t X = mat (trace X) + t *\<^sub>R X"

text \<open>Evaluated at the matrix units, $\Phi_t(X)=\sum_kR_kXR_k^*$ is a system of polynomial equations
for the coordinates of the vectors.\<close>

lemma sum_list_entry:
  "(\<Sum>R\<leftarrow>Rs. (F R :: complex ^ 'n ^ 'm)) $ i $ j = (\<Sum>R\<leftarrow>Rs. F R $ i $ j)"
  by (induction Rs) simp_all

lemma sandwich_unit_entry:
  fixes R :: "complex ^ 'd::finite ^ 'd"
  shows "(R ** (\<chi> a b. if a = l \<and> b = j then 1 else 0) ** adj R) $ i $ k = R $ i $ l * cnj (R $ k $ j)"
proof -
  have "(R ** (\<chi> a b. if a = l \<and> b = j then 1 else 0)) $ i $ b = (if b = j then R $ i $ l else 0)" for b
  proof -
    have "(R ** (\<chi> a b. if a = l \<and> b = j then 1 else 0)) $ i $ b
        = (\<Sum>a\<in>UNIV. if a = l then (if b = j then R $ i $ a else 0) else 0)"
      unfolding matrix_matrix_mult_def vec_lambda_beta by (intro sum.cong refl) simp
    thus ?thesis by simp
  qed
  note entry = this
  have "(R ** (\<chi> a b. if a = l \<and> b = j then 1 else 0) ** adj R) $ i $ k
      = (\<Sum>b\<in>UNIV. if b = j then R $ i $ l * cnj (R $ k $ b) else 0)"
    unfolding matrix_matrix_mult_def[of _ "adj R"] vec_lambda_beta entry
    by (intro sum.cong refl) (simp add: adj_def)
  thus ?thesis by simp
qed

lemma rank_one_kraus_entries:
  fixes Rs :: "(complex ^ 'd::finite ^ 'd) list"
  assumes "rank_one_kraus (depolarizing_map t) Rs"
  shows "(\<Sum>R\<leftarrow>Rs. R $ i $ l * cnj (R $ k $ j))
           = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0)"
proof -
  define X :: "complex ^ 'd ^ 'd" where "X = (\<chi> a b. if a = l \<and> b = j then 1 else 0)"
  have tr: "trace X = (if j = l then 1 else 0)"
  proof -
    have "trace X = (\<Sum>a\<in>UNIV. if a = l then (if j = l then 1 else 0) else 0)"
      unfolding trace_def X_def vec_lambda_beta by (intro sum.cong refl) auto
    thus ?thesis by simp
  qed
  have "(\<Sum>R\<leftarrow>Rs. R $ i $ l * cnj (R $ k $ j)) = (\<Sum>R\<leftarrow>Rs. R ** X ** adj R) $ i $ k"
    unfolding sum_list_entry X_def sandwich_unit_entry ..
  also have "(\<Sum>R\<leftarrow>Rs. R ** X ** adj R) = depolarizing_map t X"
    using assms unfolding rank_one_kraus_def by simp
  also have "depolarizing_map t X $ i $ k
      = (if i = k then trace X else 0) + of_real t * X $ i $ k"
    by (simp add: depolarizing_map_def mat_def) (simp add: scaleR_conv_of_real)
  also have "X $ i $ k = (if i = l \<and> j = k then 1 else 0)" by (auto simp: X_def)
  finally show ?thesis unfolding tr by (cases "i = k"; cases "j = l") simp_all
qed

text \<open>A list of $d^2$ such matrices gives vectors indexed by \<open>'d \<times> 'd\<close>.\<close>

lemma rank_one_kraus_vectors:
  fixes Rs :: "(complex ^ 'd::finite ^ 'd) list"
  assumes K: "rank_one_kraus (depolarizing_map t) Rs" and n: "length Rs = CARD('d) * CARD('d)"
  shows "\<exists>(c :: 'd \<times> 'd \<Rightarrow> nat) x y. bij_betw c UNIV {..<length Rs} \<and> (\<forall>m. Rs ! c m = outer (x m) (y m)) \<and> square_decomposition t x y"
proof -
  obtain c :: "'d \<times> 'd \<Rightarrow> nat" where "bij_betw c UNIV {0..<CARD('d \<times> 'd)}"
    using ex_bij_betw_finite_nat[of "UNIV :: ('d \<times> 'd) set"] by auto
  hence c: "bij_betw c UNIV {..<length Rs}" by (simp add: n atLeast0LessThan)
  have cl: "c m < length Rs" for m using bij_betw_apply[OF c, of m] by simp
  have "\<exists>x y. Rs ! c m = outer x y" for m
    using K nth_mem[OF cl[of m]] unfolding rank_one_kraus_def by blast
  then obtain x y where xy: "\<And>m. Rs ! c m = outer (x m) (y m)" by metis
  have "square_decomposition t x y"
    unfolding square_decomposition_def
  proof (intro allI)
    fix i j k l :: 'd
    have "(\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))
        = (\<Sum>m\<in>UNIV. Rs ! c m $ i $ l * cnj (Rs ! c m $ k $ j))"
      unfolding xy outer_def by (simp add: mult_ac)
    also have "\<dots> = (\<Sum>m<length Rs. Rs ! m $ i $ l * cnj (Rs ! m $ k $ j))"
      by (rule sum.reindex_bij_betw[OF c])
    also have "\<dots> = (\<Sum>R\<leftarrow>Rs. R $ i $ l * cnj (R $ k $ j))"
      by (simp add: sum_list_sum_nth atLeast0LessThan)
    also note rank_one_kraus_entries[OF K]
    finally show "(\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))
        = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0)" .
  qed
  thus ?thesis using c xy by blast
qed

corollary rank_one_kraus_square:
  fixes Rs :: "(complex ^ 'd::finite ^ 'd) list"
  assumes "rank_one_kraus (depolarizing_map t) Rs" and "length Rs = CARD('d) * CARD('d)"
  shows "\<exists>x y :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. square_decomposition t x y"
  using rank_one_kraus_vectors[OF assms] by blast

lemma outer_zero: "outer 0 y = 0"
  by (simp add: outer_def vec_eq_iff)

lemma rank_one_kraus_pad:
  fixes Rs :: "(complex ^ 'd::finite ^ 'd) list"
  assumes "rank_one_kraus \<Phi> Rs"
  shows "rank_one_kraus \<Phi> (Rs @ replicate n 0)"
proof -
  have "(\<Sum>R\<leftarrow>replicate n 0. R ** X ** adj R) = (0 :: complex ^ 'd ^ 'd)" for X
    by (induction n) (simp_all add: matrix_matrix_mult_def vec_eq_iff)
  moreover have "\<exists>x y. R = outer x y" if "R \<in> set (Rs @ replicate n 0)" for R
  proof (cases "R \<in> set Rs")
    case True
    thus ?thesis using assms unfolding rank_one_kraus_def by blast
  next
    case False
    hence "R = outer 0 0" using that by (simp add: outer_zero)
    thus ?thesis by blast
  qed
  ultimately show ?thesis using assms unfolding rank_one_kraus_def by simp
qed

text \<open>So a rank of at most $d^2$ gives a decomposition with exactly $d^2$ terms.\<close>

theorem square_decomposition_of_short_list:
  fixes Rs :: "(complex ^ 'd::finite ^ 'd) list"
  assumes "rank_one_kraus (depolarizing_map t) Rs" and "length Rs \<le> CARD('d) * CARD('d)"
  shows "\<exists>x y :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. square_decomposition t x y"
  by (rule rank_one_kraus_square[OF rank_one_kraus_pad[OF assms(1), of "CARD('d) * CARD('d) - length Rs"]])
    (use assms(2) in simp)

end
