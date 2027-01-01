theory Closed_Parameter_Set
  imports Decomposition_Exists Rank_Lower_Bound
begin

section \<open>The set of parameters with $d^2$ terms is closed\<close>

lemma outer_iff_minors: "(\<exists>x y. R = outer x y) \<longleftrightarrow> (\<forall>i j k l. R $ i $ j * R $ k $ l = R $ i $ l * R $ k $ j)" for R :: "complex ^ 'd ^ 'd"
proof
  assume m: "\<forall>i j k l. R $ i $ j * R $ k $ l = R $ i $ l * R $ k $ j"
  show "\<exists>x y. R = outer x y"
  proof (cases "R = 0")
    case True
    thus ?thesis by (intro exI[of _ 0]) (simp add: outer_def vec_eq_iff)
  next
    case False
    then obtain p q where p: "R $ p $ q \<noteq> 0" by (auto simp: vec_eq_iff)
    have "R $ i $ j = R $ i $ q * (R $ p $ j / R $ p $ q)" for i j using m[rule_format, of i j p q] p by (simp add: field_simps)
    hence "R = outer (\<chi> i. R $ i $ q) (\<chi> j. cnj (R $ p $ j / R $ p $ q))" unfolding outer_def vec_eq_iff vec_lambda_beta complex_cnj_cnj by blast
    thus ?thesis by blast
  qed
qed (auto simp: outer_def mult_ac)

lemma norm_le_sum_entries: "norm v \<le> (\<Sum>i\<in>UNIV. norm (v $ i))" for v :: "'a::real_normed_vector ^ 'n::finite"
  unfolding norm_vec_def by (rule L2_set_le_sum) simp

theorem closed_square_rank:
  assumes d: "2 \<le> CARD('d::finite)"
  shows "closed {t. - 1 / real CARD('d) \<le> t \<and> t \<le> 1 \<and> entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _) = CARD('d) * CARD('d)}"
  (is "closed ?E")
  unfolding closed_sequential_limits
proof (intro allI impI, elim conjE)
  fix t :: "nat \<Rightarrow> real" and s assume tE: "\<forall>n. t n \<in> ?E" and lim: "t \<longlonglongrightarrow> s"
  let ?N = "CARD('d) * CARD('d)"
  have t: "- 1 / real CARD('d) \<le> t n" "t n \<le> 1" for n using tE by blast+
  have s: "- 1 / real CARD('d) \<le> s" "s \<le> 1" using LIMSEQ_le_const[OF lim] LIMSEQ_le_const2[OF lim] t by blast+
  have "\<exists>Rs :: (complex ^ 'd ^ 'd) list. length Rs = ?N \<and> rank_one_kraus (depolarizing_map (t n)) Rs" for n
  proof -
    obtain Rs :: "(complex ^ 'd ^ 'd) list" where "length Rs = entanglement_breaking_rank (depolarizing_map (t n) :: complex ^ 'd ^ 'd \<Rightarrow> _)" "rank_one_kraus (depolarizing_map (t n)) Rs"
      using entanglement_breaking_rank_attained[where 'd = 'd, of "t n"] t[of n] by (auto simp: field_simps)
    thus ?thesis using tE by fastforce
  qed
  then obtain Rs :: "nat \<Rightarrow> (complex ^ 'd ^ 'd) list" where Rs: "\<And>n. length (Rs n) = ?N" "\<And>n. rank_one_kraus (depolarizing_map (t n)) (Rs n)" by metis
  obtain c :: "'d \<times> 'd \<Rightarrow> nat" where c: "bij_betw c UNIV {..<?N}"
    using finite_same_card_bij[of "UNIV :: ('d \<times> 'd) set" "{..<?N}"] by auto
  define R where "R n = (\<chi> m. Rs n ! c m)" for n
  have to_list: "(\<Sum>A\<leftarrow>As. g A) = (\<Sum>m\<in>UNIV. g (As ! c m))" if "length As = ?N" for As :: "(complex ^ 'd ^ 'd) list" and g :: "complex ^ 'd ^ 'd \<Rightarrow> complex"
  proof -
    have "(\<Sum>A\<leftarrow>As. g A) = (\<Sum>i<?N. g (As ! i))" using that by (simp add: sum_list_sum_nth atLeast0LessThan)
    also have "\<dots> = (\<Sum>m\<in>UNIV. g (As ! c m))" by (rule sum.reindex_bij_betw[OF c, symmetric])
    finally show ?thesis .
  qed
  have ent: "(\<Sum>m\<in>UNIV. R n $ m $ i $ l * cnj (R n $ m $ k $ j)) = (if i = k \<and> j = l then 1 else 0) + of_real (t n) * (if i = l \<and> j = k then 1 else 0)" for n i j k l
    using rank_one_kraus_entries[OF Rs(2)[of n], of i l k j] to_list[OF Rs(1)[of n]] by (simp add: R_def)
  have rk: "R n $ m $ i $ j * R n $ m $ k $ l = R n $ m $ i $ l * R n $ m $ k $ j" for n m i j k l
  proof -
    have "Rs n ! c m \<in> set (Rs n)" using bij_betw_apply[OF c, of m] Rs(1)[of n] by (intro nth_mem) simp
    hence "\<exists>x y. Rs n ! c m = outer x y" using Rs(2)[of n] unfolding rank_one_kraus_def by blast
    thus ?thesis unfolding outer_iff_minors by (simp add: R_def)
  qed
  have bd: "cmod (R n $ m $ i $ j) \<le> 2" for n m i j
  proof -
    have "complex_of_real (\<Sum>m\<in>UNIV. (cmod (R n $ m $ i $ j))\<^sup>2) = of_real (1 + t n * (if i = j then 1 else 0))"
      unfolding of_real_sum complex_norm_square ent by (cases "i = j") simp_all
    hence "(\<Sum>m\<in>UNIV. (cmod (R n $ m $ i $ j))\<^sup>2) = 1 + t n * (if i = j then 1 else 0)" unfolding of_real_eq_iff .
    also have "\<dots> \<le> 2\<^sup>2" using t(2)[of n] by simp
    finally have "(\<Sum>m\<in>UNIV. (cmod (R n $ m $ i $ j))\<^sup>2) \<le> 2\<^sup>2" .
    moreover have "(cmod (R n $ m $ i $ j))\<^sup>2 \<le> (\<Sum>m\<in>UNIV. (cmod (R n $ m $ i $ j))\<^sup>2)" by (rule member_le_sum) simp_all
    ultimately have "(cmod (R n $ m $ i $ j))\<^sup>2 \<le> 2\<^sup>2" by linarith
    thus ?thesis by (rule power2_le_imp_le) simp
  qed
  have "norm (R n) \<le> (\<Sum>m\<in>(UNIV :: ('d \<times> 'd) set). \<Sum>i\<in>(UNIV :: 'd set). \<Sum>j\<in>(UNIV :: 'd set). 2)" for n
  proof -
    have "norm (R n) \<le> (\<Sum>m\<in>UNIV. norm (R n $ m))" by (rule norm_le_sum_entries)
    also have "\<dots> \<le> (\<Sum>m\<in>UNIV. \<Sum>i\<in>UNIV. norm (R n $ m $ i))" by (intro sum_mono norm_le_sum_entries)
    also have "\<dots> \<le> (\<Sum>m\<in>UNIV. \<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. norm (R n $ m $ i $ j))" by (intro sum_mono norm_le_sum_entries)
    also have "\<dots> \<le> (\<Sum>m\<in>(UNIV :: ('d \<times> 'd) set). \<Sum>i\<in>(UNIV :: 'd set). \<Sum>j\<in>(UNIV :: 'd set). 2)" by (intro sum_mono bd)
    finally show ?thesis .
  qed
  hence "bounded (range R)" unfolding bounded_iff by blast
  then obtain L r where r: "strict_mono (r :: nat \<Rightarrow> nat)" and L: "(R \<circ> r) \<longlonglongrightarrow> L" using bounded_imp_convergent_subsequence by blast
  have e: "(\<lambda>n. R (r n) $ m $ i $ j) \<longlonglongrightarrow> L $ m $ i $ j" for m i j using L unfolding o_def by (intro tendsto_vec_nth)
  have tr: "(\<lambda>n. t (r n)) \<longlonglongrightarrow> s" using LIMSEQ_subseq_LIMSEQ[OF lim r] by (simp add: o_def)
  have entL: "(\<Sum>m\<in>UNIV. L $ m $ i $ l * cnj (L $ m $ k $ j)) = (if i = k \<and> j = l then 1 else 0) + of_real s * (if i = l \<and> j = k then 1 else 0)" for i j k l
  proof (rule LIMSEQ_unique)
    show "(\<lambda>n. \<Sum>m\<in>UNIV. R (r n) $ m $ i $ l * cnj (R (r n) $ m $ k $ j)) \<longlonglongrightarrow> (\<Sum>m\<in>UNIV. L $ m $ i $ l * cnj (L $ m $ k $ j))" by (intro tendsto_intros e)
    show "(\<lambda>n. \<Sum>m\<in>UNIV. R (r n) $ m $ i $ l * cnj (R (r n) $ m $ k $ j)) \<longlonglongrightarrow> (if i = k \<and> j = l then 1 else 0) + of_real s * (if i = l \<and> j = k then 1 else 0)"
      unfolding ent by (intro tendsto_intros tr)
  qed
  have rkL: "\<exists>x y. L $ m = outer x y" for m
    unfolding outer_iff_minors
  proof (intro allI)
    fix i j k l
    show "L $ m $ i $ j * L $ m $ k $ l = L $ m $ i $ l * L $ m $ k $ j"
    proof (rule LIMSEQ_unique)
      show "(\<lambda>n. R (r n) $ m $ i $ j * R (r n) $ m $ k $ l) \<longlonglongrightarrow> L $ m $ i $ j * L $ m $ k $ l" by (intro tendsto_intros e)
      show "(\<lambda>n. R (r n) $ m $ i $ j * R (r n) $ m $ k $ l) \<longlonglongrightarrow> L $ m $ i $ l * L $ m $ k $ j" unfolding rk[of _ m i j k l] by (intro tendsto_intros e)
    qed
  qed
  define As where "As = map (\<lambda>i. L $ the_inv_into UNIV c i) [0..<?N]"
  have As: "length As = ?N" "As ! c m = L $ m" for m
    using bij_betw_apply[OF c, of m] the_inv_into_f_f[OF bij_betw_imp_inj_on[OF c], of m] by (simp_all add: As_def)
  have "depolarizing_map s X = (\<Sum>A\<leftarrow>As. A ** X ** adj A)" for X
  proof (rule kraus_from_entries)
    show "(\<Sum>A\<leftarrow>As. A $ i $ j * cnj (A $ k $ l)) = (if i = k \<and> j = l then 1 else 0) + of_real s * (if i = j \<and> k = l then 1 else 0)" for i j k l
      unfolding to_list[OF As(1)] As(2) entL by (simp only: eq_commute[of l])
  qed
  moreover have "\<exists>x y. A = outer x y" if A: "A \<in> set As" for A
  proof -
    obtain m where "A = L $ m" using A unfolding As_def set_map by blast
    thus ?thesis using rkL by blast
  qed
  ultimately have "rank_one_kraus (depolarizing_map s) As" unfolding rank_one_kraus_def by blast
  hence "entanglement_breaking_rank (depolarizing_map s :: complex ^ 'd ^ 'd \<Rightarrow> _) = ?N"
  proof (rule entanglement_breaking_rank_square[OF _ As(1)])
    have "- 1 \<le> - 1 / real CARD('d)" by (simp add: field_simps)
    thus "0 < real CARD('d) + s" using s(1) d by linarith
  qed
  thus "s \<in> ?E" using s by blast
qed

end
