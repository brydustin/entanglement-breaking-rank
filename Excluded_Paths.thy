theory Excluded_Paths
  imports Decomposition_Paths Rank_Bounds
begin

section \<open>Paths that do not exist\<close>

text \<open>In dimension four there is no path on $[0,1]$. In every dimension $d\ge2$ a path cannot end at a nondegenerate SIC.\<close>

lemma path_kraus_list:
  fixes x y :: "real \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes P: "decomposition_path a x y" and t: "t \<in> {a..1}"
  obtains ks where "distinct ks" "set ks = UNIV" "rank_one_kraus (depolarizing_map t) (map (\<lambda>k. outer (x t k) (y t k)) ks)"
proof -
  obtain ks :: "('d \<times> 'd) list" where ks: "set ks = UNIV" "distinct ks" using finite_distinct_list[of "UNIV :: ('d \<times> 'd) set"] by auto
  have "depolarizing_map t X = (\<Sum>R\<leftarrow>map (\<lambda>k. outer (x t k) (y t k)) ks. R ** X ** adj R)" for X
  proof -
    have "depolarizing_map t X = (\<Sum>k\<in>set ks. outer (x t k) (y t k) ** X ** adj (outer (x t k) (y t k)))"
      using P t unfolding decomposition_path_def ks(1) by blast
    also have "\<dots> = (\<Sum>k\<leftarrow>ks. outer (x t k) (y t k) ** X ** adj (outer (x t k) (y t k)))" by (rule sum.distinct_set_conv_list[OF ks(2)])
    finally show ?thesis by (simp only: map_map comp_def)
  qed
  hence "rank_one_kraus (depolarizing_map t) (map (\<lambda>k. outer (x t k) (y t k)) ks)" unfolding rank_one_kraus_def by auto
  with ks that show ?thesis by blast
qed

theorem no_path_dimension_four: "\<not> (\<exists>x y :: real \<Rightarrow> 4 \<times> 4 \<Rightarrow> complex ^ 4. decomposition_path 0 x y)"
proof
  assume "\<exists>x y :: real \<Rightarrow> 4 \<times> 4 \<Rightarrow> complex ^ 4. decomposition_path 0 x y"
  then obtain x y :: "real \<Rightarrow> 4 \<times> 4 \<Rightarrow> complex ^ 4" where P: "decomposition_path 0 x y" by blast
  have h: "1 / 2 \<in> {0..1 :: real}" by simp
  obtain ks where ks: "distinct ks" "set ks = UNIV" "rank_one_kraus (depolarizing_map (1 / 2)) (map (\<lambda>k. outer (x (1 / 2) k) (y (1 / 2) k)) ks)"
    by (rule path_kraus_list[OF P h])
  have "17 \<le> length (map (\<lambda>k. outer (x (1 / 2) k) (y (1 / 2) k)) ks)" by (rule no_short_decomposition_four[OF _ _ _ _ ks(3)]) simp_all
  moreover have "length ks = 16" using distinct_card[OF ks(1)] unfolding ks(2) by simp
  ultimately show False by simp
qed

lemma path_square_decomposition:
  fixes x y :: "real \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes P: "decomposition_path a x y" and t: "t \<in> {a..1}"
  shows "square_decomposition t (x t) (y t)"
  unfolding square_decomposition_def
proof (intro allI)
  fix i j k l
  obtain ks where ks: "distinct ks" "set ks = UNIV" "rank_one_kraus (depolarizing_map t) (map (\<lambda>k. outer (x t k) (y t k)) ks)"
    by (rule path_kraus_list[OF P t])
  have "(\<Sum>m\<in>UNIV. x t m $ i * cnj (x t m $ k) * (y t m $ j * cnj (y t m $ l))) = (\<Sum>m\<in>set ks. outer (x t m) (y t m) $ i $ l * cnj (outer (x t m) (y t m) $ k $ j))"
    unfolding ks(2) by (rule sum.cong) (simp_all add: outer_def mult_ac)
  also have "\<dots> = (\<Sum>R\<leftarrow>map (\<lambda>k. outer (x t k) (y t k)) ks. R $ i $ l * cnj (R $ k $ j))"
    unfolding sum.distinct_set_conv_list[OF ks(1)] map_map comp_def ..
  also have "\<dots> = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0)" by (rule rank_one_kraus_entries[OF ks(3)])
  finally show "(\<Sum>m\<in>UNIV. x t m $ i * cnj (x t m $ k) * (y t m $ j * cnj (y t m $ l))) = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0)" .
qed

lemma normal_decomposition_rephased:
  assumes N: "normal_decomposition t x y" and c: "\<And>k. cnj (c k) * c k = 1"
  shows "normal_decomposition t (\<lambda>k. c k *s x k) (\<lambda>k. c k *s y k)"
proof -
  have s: "cinner (p *s u) (q *s v) = cnj p * q * cinner u v" for p q and u v :: "complex ^ 'd" by (simp add: cinner_def sum_distrib_left mult_ac)
  have e: "(c m *s x m) $ i * cnj ((c m *s x m) $ k) * ((c m *s y m) $ j * cnj ((c m *s y m) $ l)) = x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l))" for m i j k l
  proof -
    have "(c m *s x m) $ i * cnj ((c m *s x m) $ k) * ((c m *s y m) $ j * cnj ((c m *s y m) $ l))
        = (cnj (c m) * c m) * (cnj (c m) * c m) * (x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))" by simp
    thus ?thesis unfolding c by simp
  qed
  have o: "cinner (c j *s x j) (c k *s x k) * cinner (c k *s y k) (c j *s y j) = cinner (x j) (x k) * cinner (y k) (y j)" for j k
  proof -
    have "cinner (c j *s x j) (c k *s x k) * cinner (c k *s y k) (c j *s y j) = (cnj (c j) * c j) * (cnj (c k) * c k) * (cinner (x j) (x k) * cinner (y k) (y j))" unfolding s by simp
    thus ?thesis unfolding c by simp
  qed
  show ?thesis using N unfolding normal_decomposition_def e o by (simp only: s c mult_1 simp_thms) blast
qed

lemma path_normal_decomposition:
  fixes x y :: "real \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes P: "decomposition_path a x y" and t: "a \<le> t" "0 < t" "t < 1" and d: "2 \<le> CARD('d)"
  shows "\<exists>y'. normal_decomposition t (\<lambda>k. (1 / norm (x t k)) *\<^sub>R x t k) y'"
proof -
  have tI: "t \<in> {a..1}" using t by simp
  have tl: "- 1 \<le> t * real CARD('d)" using t(2) by (smt (verit) mult_nonneg_nonneg of_nat_0_le_iff)
  obtain p q where pq: "\<And>k. p k \<noteq> 0" and N: "normal_decomposition t (\<lambda>k. p k *s x t k) (\<lambda>k. q k *s y t k)"
    using normal_decomposition_multiples[OF path_square_decomposition[OF P tI] _ t(3) tl d] t(2) by auto
  define c where "c k = of_real (cmod (p k)) / p k" for k
  have cc: "cnj (c k) * c k = 1" for k
  proof -
    have "cnj (c k) * c k = of_real ((cmod (c k))\<^sup>2)" by (metis complex_norm_square mult.commute)
    also have "cmod (c k) = 1" using pq[of k] by (simp add: c_def norm_divide)
    finally show ?thesis by simp
  qed
  have R: "normal_decomposition t (\<lambda>k. c k *s (p k *s x t k)) (\<lambda>k. c k *s (q k *s y t k))" by (rule normal_decomposition_rephased[OF N cc])
  have "c k *s (p k *s x t k) = (1 / norm (x t k)) *\<^sub>R x t k" for k
  proof -
    have e: "c k *s (p k *s x t k) = cmod (p k) *\<^sub>R x t k" using pq[of k] by (simp add: c_def vec_eq_iff scaleR_conv_of_real[where 'a = complex])
    have "cinner (c k *s (p k *s x t k)) (c k *s (p k *s x t k)) = 1" by (rule normal_decompositionD(1)[OF R])
    hence "complex_of_real ((norm (cmod (p k) *\<^sub>R x t k))\<^sup>2) = of_real 1" unfolding e cinner_self_norm by simp
    hence "(norm (cmod (p k) *\<^sub>R x t k))\<^sup>2 = 1" unfolding of_real_eq_iff .
    hence "norm (cmod (p k) *\<^sub>R x t k) = 1" by (metis abs_norm_cancel power2_eq_1_iff abs_neg_one abs_one)
    hence "cmod (p k) * norm (x t k) = 1" by simp
    hence "cmod (p k) = 1 / norm (x t k)" by (metis nonzero_eq_divide_eq mult_zero_right zero_neq_one)
    thus ?thesis unfolding e by simp
  qed
  hence "normal_decomposition t (\<lambda>k. (1 / norm (x t k)) *\<^sub>R x t k) (\<lambda>k. c k *s (q k *s y t k))" using R by (simp only:)
  thus ?thesis by blast
qed

theorem no_path_to_nondegenerate_sic:
  fixes x y :: "real \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes P: "decomposition_path a x y" and a: "a < 1" and d: "2 \<le> CARD('d)"
  shows "\<not> nondegenerate_sic (\<lambda>k. (1 / norm (x 1 k)) *\<^sub>R x 1 k)"
proof (cases "\<exists>k. x 1 k = 0")
  case True
  then obtain k where "x 1 k = 0" by blast
  hence "cinner ((1 / norm (x 1 k)) *\<^sub>R x 1 k) ((1 / norm (x 1 k)) *\<^sub>R x 1 k) \<noteq> 1" by (simp add: cinner_def)
  thus ?thesis unfolding nondegenerate_sic_def sic_def by blast
next
  case False
  define b where "b = max a 0"
  define t where "t n = 1 - (1 - b) / (real n + 2)" for n :: nat
  have b: "0 \<le> b" "a \<le> b" "b < 1" using a by (simp_all add: b_def)
  have t: "0 < t n" "a \<le> t n" "t n < 1" for n
  proof -
    have "(1 - b) / (real n + 2) < (1 - b) / 1" using b(3) by (intro divide_strict_left_mono) simp_all
    hence q: "(1 - b) / (real n + 2) < 1 - b" by simp
    show "0 < t n" unfolding t_def using q b by linarith
    show "a \<le> t n" unfolding t_def using q b by linarith
    show "t n < 1" using b(3) by (simp add: t_def)
  qed
  have "(\<lambda>n. (1 - b) * inverse (real (n + 2))) \<longlonglongrightarrow> (1 - b) * 0" by (intro tendsto_intros LIMSEQ_ignore_initial_segment[OF lim_inverse_n])
  from tendsto_diff[OF tendsto_const[of 1] this] have "(\<lambda>n. 1 - (1 - b) * inverse (real (n + 2))) \<longlonglongrightarrow> 1" by simp
  moreover have "t = (\<lambda>n. 1 - (1 - b) * inverse (real (n + 2)))" by (simp add: t_def fun_eq_iff divide_inverse)
  ultimately have lim: "t \<longlonglongrightarrow> 1" by (simp only:)
  have "\<forall>n. \<exists>y'. normal_decomposition (t n) (\<lambda>k. (1 / norm (x (t n) k)) *\<^sub>R x (t n) k) y'" using path_normal_decomposition[OF P t(2,1,3) d] by blast
  then obtain y' where N: "\<And>n. normal_decomposition (t n) (\<lambda>k. (1 / norm (x (t n) k)) *\<^sub>R x (t n) k) (y' n)" by metis
  have X: "(\<lambda>n. (1 / norm (x (t n) k)) *\<^sub>R x (t n) k) \<longlonglongrightarrow> (1 / norm (x 1 k)) *\<^sub>R x 1 k" for k
  proof -
    have "continuous_on {a..1} (\<lambda>t. x t k)" using P unfolding decomposition_path_def by blast
    hence "(\<lambda>n. x (t n) k) \<longlonglongrightarrow> x 1 k" by (rule continuous_on_tendsto_compose[OF _ lim]) (use a t in \<open>simp_all add: less_imp_le\<close>)
    moreover have "x 1 k \<noteq> 0" using False by blast
    hence "norm (x 1 k) \<noteq> 0" by simp
    ultimately show ?thesis by (intro tendsto_intros)
  qed
  show ?thesis by (rule no_limit_at_nondegenerate_sic[OF N t(1,3) lim d X])
qed

end
