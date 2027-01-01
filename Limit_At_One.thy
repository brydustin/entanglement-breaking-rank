theory Limit_At_One
  imports Rank_Bounds
begin

section \<open>The limit $t\to1$\<close>

text \<open>A SIC is a family of $d^2$ unit vectors with $|\langle s_j,s_k\rangle|^2=\frac1{d+1}$ for $j\ne k$.  Limits of
decompositions at $t_n\to1$ are SICs with a nonzero solution $v$ of a linear system.\<close>

definition sic :: "('d \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> bool" where
  "sic s \<longleftrightarrow> (\<forall>k. cinner (s k) (s k) = 1) \<and> (\<forall>j k. j \<noteq> k \<longrightarrow> (cmod (cinner (s j) (s k)))\<^sup>2 = 1 / (real CARD('d) + 1))"

definition sic_deformation :: "('d \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow> bool" where
  "sic_deformation s v \<longleftrightarrow> (\<forall>k. cinner (s k) (v k) = 0) \<and>
     (\<forall>j k. cinner (s k) (s j) * cinner (s j) (v k) = cinner (s j) (s k) * cinner (s k) (v j))"

definition nondegenerate_sic :: "('d \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> bool" where
  "nondegenerate_sic s \<longleftrightarrow> sic s \<and> (\<forall>v. sic_deformation s v \<longrightarrow> (\<forall>k. v k = 0))"

lemma Im_of_real_mult: "Im (of_real r * z) = r * Im z" and Re_of_real_mult: "Re (of_real r * z) = r * Re z"
  by simp_all

lemma tendsto_cinner:
  fixes f g :: "nat \<Rightarrow> complex ^ 'd::finite"
  assumes "f \<longlonglongrightarrow> a" and "g \<longlonglongrightarrow> b"
  shows "(\<lambda>n. cinner (f n) (g n)) \<longlonglongrightarrow> cinner a b"
  unfolding cinner_def by (intro tendsto_intros assms)

lemma cinner_diff: "cinner (a - b) c = cinner a c - cinner b c" "cinner c (a - b) = cinner c a - cinner c b"
  by (simp_all add: cinner_def sum_subtractf algebra_simps)

lemma cinner_scaled: "cinner (r *\<^sub>R a) c = of_real r * cinner a c" "cinner c (r *\<^sub>R a) = of_real r * cinner c a"
  by (simp_all add: cinner_def sum_distrib_left scaleR_conv_of_real[of _ "_ :: complex"] mult_ac)

lemma cinner_self_norm: "cinner a a = of_real ((norm a)\<^sup>2)"
proof -
  have "cnj z * z = of_real ((norm z)\<^sup>2)" for z unfolding complex_norm_square by (rule mult.commute)
  hence "cinner a a = of_real (\<Sum>i\<in>UNIV. (norm (a $ i))\<^sup>2)" unfolding cinner_def of_real_sum by (intro sum.cong refl)
  also have "(\<Sum>i\<in>UNIV. (norm (a $ i))\<^sup>2) = (norm a)\<^sup>2" unfolding norm_vec_def L2_set_def by (simp add: sum_nonneg)
  finally show ?thesis .
qed

lemma convergent_subsequences:
  fixes f g :: "nat \<Rightarrow> 'k::finite \<Rightarrow> 'a::euclidean_space"
  assumes f: "\<And>n k. norm (f n k) \<le> C" and g: "\<And>n k. norm (g n k) \<le> C"
  shows "\<exists>r a b. strict_mono r \<and> (\<forall>k. (\<lambda>n. f (r n) k) \<longlonglongrightarrow> a k) \<and> (\<forall>k. (\<lambda>n. g (r n) k) \<longlonglongrightarrow> b k)"
proof -
  define F :: "nat \<Rightarrow> ('a \<times> 'a) ^ 'k" where "F n = (\<chi> k. (f n k, g n k))" for n
  have "norm (F n) \<le> (\<Sum>k\<in>(UNIV :: 'k set). C + C)" for n
  proof -
    have "norm (F n) \<le> (\<Sum>k\<in>UNIV. norm (F n $ k))" unfolding norm_vec_def by (rule L2_set_le_sum) simp
    also have "\<dots> \<le> (\<Sum>k\<in>(UNIV :: 'k set). C + C)"
    proof (rule sum_mono)
      fix k
      have "norm (f n k, g n k) \<le> norm (f n k) + norm (g n k)" by (rule norm_Pair_le)
      also have "\<dots> \<le> C + C" by (rule add_mono[OF f g])
      finally show "norm (F n $ k) \<le> C + C" by (simp add: F_def)
    qed
    finally show ?thesis .
  qed
  hence "\<forall>n. F n \<in> cball 0 (\<Sum>k\<in>(UNIV :: 'k set). C + C)" by simp
  moreover have "seq_compact (cball (0 :: ('a \<times> 'a) ^ 'k) (\<Sum>k\<in>(UNIV :: 'k set). C + C))"
    using compact_cball compact_eq_seq_compact_metric by blast
  ultimately obtain l r where r: "strict_mono r" "(F \<circ> r) \<longlonglongrightarrow> l" unfolding seq_compact_def by blast
  have "(\<lambda>n. F (r n) $ k) \<longlonglongrightarrow> l $ k" for k using tendsto_vec_nth[OF r(2)] by (simp add: o_def)
  hence "(\<lambda>n. f (r n) k) \<longlonglongrightarrow> fst (l $ k)" "(\<lambda>n. g (r n) k) \<longlonglongrightarrow> snd (l $ k)" for k
    using tendsto_fst[of "\<lambda>n. F (r n) $ k" "l $ k"] tendsto_snd[of "\<lambda>n. F (r n) $ k" "l $ k"] by (simp_all add: F_def)
  thus ?thesis using r(1) by (intro exI[of _ r] exI[of _ "\<lambda>k. fst (l $ k)"] exI[of _ "\<lambda>k. snd (l $ k)"]) blast
qed

lemma one_minus_nu:
  assumes t: "0 < t" "t < 1" and D: "D \<ge> 2"
  shows "2 * (1 - nu D t) / (1 - t) = 2 * (D - 1) / ((D + t) * (1 + nu D t))" and "0 \<le> nu D t"
proof -
  have nu2: "(nu D t)\<^sup>2 = (1 + t * D) / (D + t)" unfolding nu_def using t D by simp
  show n: "0 \<le> nu D t" unfolding nu_def using t D by simp
  have "(1 - nu D t) * (1 + nu D t) = 1 - (nu D t)\<^sup>2" by (simp add: power2_eq_square algebra_simps)
  also have "\<dots> * (D + t) = (D - 1) * (1 - t)" unfolding nu2 using t D by (simp add: field_simps)
  finally have "(1 - nu D t) * ((D + t) * (1 + nu D t)) = (D - 1) * (1 - t)" by (simp add: mult_ac)
  moreover have "(D + t) * (1 + nu D t) > 0" using t D n by (intro mult_pos_pos) simp_all
  moreover have "2 * a / (1 - t) = 2 * (D - 1) / P" if "a * P = (D - 1) * (1 - t)" "P > 0" for a P
  proof -
    have "2 * a * P = 2 * (D - 1) * (1 - t)" using that(1) by algebra
    thus ?thesis using that(2) t by (subst frac_eq_eq) simp_all
  qed
  ultimately show "2 * (1 - nu D t) / (1 - t) = 2 * (D - 1) / ((D + t) * (1 + nu D t))" by blast
qed

theorem limit_of_normal_decompositions:
  fixes x y :: "nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "\<And>n. normal_decomposition (t n) (x n) (y n)" and t: "\<And>n. 0 < t n" "\<And>n. t n < 1" and lim: "t \<longlonglongrightarrow> 1" and d: "CARD('d) \<ge> 2"
  shows "\<exists>r s v. strict_mono r \<and> sic s \<and> sic_deformation s v \<and> (\<forall>k. v k \<noteq> 0) \<and>
     (\<forall>k. (\<lambda>n. x (r n) k) \<longlonglongrightarrow> s k) \<and> (\<forall>k. (\<lambda>n. y (r n) k) \<longlonglongrightarrow> s k) \<and>
     (\<forall>k. (\<lambda>n. (1 / sqrt (1 - t (r n))) *\<^sub>R (x (r n) k - y (r n) k)) \<longlonglongrightarrow> v k)"
proof -
  let ?D = "real CARD('d)"
  have D: "?D \<ge> 2" using d by simp
  define e where "e n = sqrt (1 - t n)" for n
  have e: "e n > 0" "e n * e n = 1 - t n" for n using t(2)[of n] by (simp_all add: e_def)
  define V where "V n k = (1 / e n) *\<^sub>R (x n k - y n k)" for n k
  note ND = normal_decompositionD[OF N]
  have yx: "cinner (x n k) (y n k) = of_real (nu ?D (t n))" for n k by (subst cinner_commute) (simp add: ND(3))
  have normV: "(norm (V n k))\<^sup>2 = 2 * (?D - 1) / ((?D + t n) * (1 + nu ?D (t n)))" for n k
  proof -
    have "complex_of_real ((norm (V n k))\<^sup>2) = of_real (1 / e n * (1 / e n)) * (cinner (x n k - y n k) (x n k - y n k))"
      unfolding cinner_self_norm[symmetric] V_def cinner_scaled of_real_mult by (simp only: mult.assoc)
    also have "1 / e n * (1 / e n) = 1 / (1 - t n)" unfolding e(2)[symmetric] by simp
    also have "cinner (x n k - y n k) (x n k - y n k) = of_real (2 * (1 - nu ?D (t n)))"
      unfolding cinner_diff ND yx by simp
    finally have "(norm (V n k))\<^sup>2 = 2 * (1 - nu ?D (t n)) / (1 - t n)" unfolding of_real_mult[symmetric] of_real_eq_iff by simp
    thus ?thesis unfolding one_minus_nu(1)[OF t D] .
  qed
  have "norm (x n k) \<le> 2" for n k
  proof -
    have "(norm (x n k))\<^sup>2 = 1" using ND(1)[of n k] unfolding cinner_self_norm by (simp only: of_real_eq_1_iff)
    thus ?thesis by (auto simp: power2_eq_1_iff)
  qed
  moreover have "norm (V n k) \<le> 2" for n k
  proof -
    have "(?D + t n) * 1 \<le> (?D + t n) * (1 + nu ?D (t n))" using one_minus_nu(2)[OF t D, of n] t(1)[of n] by (intro mult_left_mono) simp_all
    hence p: "?D + t n \<le> (?D + t n) * (1 + nu ?D (t n))" by simp
    have "?D - 1 \<le> (?D + t n) * (1 + nu ?D (t n))" using p t(1)[of n] by linarith
    moreover have "0 < (?D + t n) * (1 + nu ?D (t n))" using p t(1)[of n] D by linarith
    ultimately have "(norm (V n k))\<^sup>2 \<le> 2" unfolding normV by (simp add: divide_le_eq)
    hence "(norm (V n k))\<^sup>2 \<le> 2\<^sup>2" by simp
    thus ?thesis by (rule power2_le_imp_le) simp
  qed
  ultimately obtain r s v where r: "strict_mono r" and xs: "\<And>k. (\<lambda>n. x (r n) k) \<longlonglongrightarrow> s k" and Vv: "\<And>k. (\<lambda>n. V (r n) k) \<longlonglongrightarrow> v k"
    using convergent_subsequences[of x 2 V] by blast
  have tr: "(\<lambda>n. t (r n)) \<longlonglongrightarrow> 1" using LIMSEQ_subseq_LIMSEQ[OF lim r] by (simp add: o_def)
  have er: "(\<lambda>n. e (r n)) \<longlonglongrightarrow> 0" unfolding e_def using tendsto_real_sqrt[OF tendsto_diff[OF tendsto_const[of 1] tr]] by simp
  have ys: "(\<lambda>n. y (r n) k) \<longlonglongrightarrow> s k" for k
  proof -
    have "y n k = x n k - e n *\<^sub>R V n k" for n using e(1)[of n] by (simp add: V_def)
    moreover have "(\<lambda>n. x (r n) k - e (r n) *\<^sub>R V (r n) k) \<longlonglongrightarrow> s k - 0 *\<^sub>R v k" by (intro tendsto_intros xs er Vv)
    ultimately show ?thesis by simp
  qed
  have nur: "(\<lambda>n. nu ?D (t (r n))) \<longlonglongrightarrow> 1"
  proof -
    have "(\<lambda>n. sqrt ((1 + t (r n) * ?D) / (?D + t (r n)))) \<longlonglongrightarrow> sqrt ((1 + 1 * ?D) / (?D + 1))" by (intro tendsto_intros tr) (use D in simp)
    thus ?thesis using D by (simp add: nu_def add.commute)
  qed
  have taur: "(\<lambda>n. tau ?D (t (r n))) \<longlonglongrightarrow> 1 / (?D + 1)" unfolding tau_def by (intro tendsto_intros tr) (use D in simp)
  have un: "cinner (s k) (s k) = 1" for k
    using LIMSEQ_unique[OF tendsto_cinner[OF xs[of k] xs[of k]]] unfolding ND(1) by (simp add: tendsto_const_iff)
  have G: "(cmod (cinner (s j) (s k)))\<^sup>2 = 1 / (?D + 1)" if jk: "j \<noteq> k" for j k
  proof -
    have "(\<lambda>n. cinner (x (r n) j) (x (r n) k) * cinner (y (r n) k) (y (r n) j)) \<longlonglongrightarrow> cinner (s j) (s k) * cinner (s k) (s j)"
      by (intro tendsto_mult tendsto_cinner xs ys)
    hence "(\<lambda>n. complex_of_real (tau ?D (t (r n)))) \<longlonglongrightarrow> cinner (s j) (s k) * cinner (s k) (s j)" unfolding ND(4)[OF jk] .
    moreover have "(\<lambda>n. complex_of_real (tau ?D (t (r n)))) \<longlonglongrightarrow> of_real (1 / (?D + 1))" by (intro tendsto_of_real taur)
    ultimately have "cinner (s j) (s k) * cinner (s k) (s j) = of_real (1 / (?D + 1))" by (rule LIMSEQ_unique)
    moreover have "cinner (s j) (s k) * cinner (s k) (s j) = of_real ((cmod (cinner (s j) (s k)))\<^sup>2)"
      unfolding complex_norm_square by (simp only: cinner_commute[of "s k" "s j"])
    ultimately show ?thesis by (simp only: of_real_eq_iff)
  qed
  have sv: "cinner (s k) (v k) = 0" for k
  proof -
    have "cinner (x n k) (V n k) + cinner (y n k) (V n k) = 0" for n
      unfolding V_def cinner_scaled cinner_diff ND yx distrib_left[symmetric] by simp
    moreover have "(\<lambda>n. cinner (x (r n) k) (V (r n) k) + cinner (y (r n) k) (V (r n) k)) \<longlonglongrightarrow> cinner (s k) (v k) + cinner (s k) (v k)"
      by (intro tendsto_add tendsto_cinner xs ys Vv)
    ultimately show ?thesis by (simp add: tendsto_const_iff)
  qed
  have sym: "cinner (s k) (s j) * cinner (s j) (v k) = cinner (s j) (s k) * cinner (s k) (v j)" if jk: "j \<noteq> k" for j k
  proof -
    have R: "(cmod (cinner (y n j) (x n k)))\<^sup>2 = (cmod (cinner (x n j) (y n k)))\<^sup>2" for n
    proof -
      have "(t n)\<^sup>2 \<noteq> 1" "?D + t n > 0" using t[of n] D by (auto simp: power2_eq_1_iff)
      from normal_relations(2,3)[OF N _ this jk] show ?thesis using t(1)[of n] by simp
    qed
    define a b c c' where "a n = cinner (x n j) (x n k)" and "b n = cinner (y n j) (y n k)" and "c n = cinner (x n j) (y n k)" and "c' n = cinner (y n j) (x n k)" for n
    have ab: "a n - b n = of_real (e n) * (cinner (V n j) (x n k) + cinner (y n j) (V n k))"
      and cc: "c' n - c n = of_real (e n) * (cinner (x n j) (V n k) - cinner (V n j) (x n k))" for n
    proof -
      have "of_real (e n) * cinner (V n j) u = cinner (x n j) u - cinner (y n j) u" "of_real (e n) * cinner u (V n k) = cinner u (x n k) - cinner u (y n k)" for u
        unfolding V_def cinner_scaled cinner_diff using e(1)[of n] by simp_all
      thus "a n - b n = of_real (e n) * (cinner (V n j) (x n k) + cinner (y n j) (V n k))"
        and "c' n - c n = of_real (e n) * (cinner (x n j) (V n k) - cinner (V n j) (x n k))"
        unfolding a_def b_def c_def c'_def distrib_left right_diff_distrib by simp_all
    qed
    have "Im ((cinner (V n j) (x n k) + cinner (y n j) (V n k)) * cnj (a n)) = 0" for n
    proof -
      have "a n * cnj (b n) = of_real (tau ?D (t n))"
        using ND(4)[OF jk, of n] unfolding a_def b_def by (simp only: cinner_commute[of "y n k" "y n j"])
      hence "b n * cnj (a n) = of_real (tau ?D (t n))" by (metis complex_cnj_cnj complex_cnj_complex_of_real complex_cnj_mult mult.commute)
      hence "Im ((a n - b n) * cnj (a n)) = 0" unfolding left_diff_distrib by simp
      hence "e n * Im ((cinner (V n j) (x n k) + cinner (y n j) (V n k)) * cnj (a n)) = 0" unfolding ab by (simp only: mult.assoc Im_of_real_mult)
      thus ?thesis using e(1)[of n] by simp
    qed
    moreover have "(\<lambda>n. Im ((cinner (V (r n) j) (x (r n) k) + cinner (y (r n) j) (V (r n) k)) * cnj (a (r n))))
        \<longlonglongrightarrow> Im ((cinner (v j) (s k) + cinner (s j) (v k)) * cnj (cinner (s j) (s k)))"
      unfolding a_def by (intro tendsto_intros tendsto_cinner xs ys Vv)
    ultimately have I: "Im ((cinner (v j) (s k) + cinner (s j) (v k)) * cnj (cinner (s j) (s k))) = 0" by (simp add: tendsto_const_iff)
    have "Re ((cinner (x n j) (V n k) - cinner (V n j) (x n k)) * cnj (c' n + c n)) = 0" for n
    proof -
      have "Re ((c' n - c n) * cnj (c' n + c n)) = (cmod (c' n))\<^sup>2 - (cmod (c n))\<^sup>2" unfolding cmod_power2 by (simp add: power2_eq_square algebra_simps)
      also have "\<dots> = 0" using R[of n] by (simp add: c_def c'_def)
      finally have "e n * Re ((cinner (x n j) (V n k) - cinner (V n j) (x n k)) * cnj (c' n + c n)) = 0" unfolding cc by (simp only: mult.assoc Re_of_real_mult)
      thus ?thesis using e(1)[of n] by simp
    qed
    moreover have "(\<lambda>n. Re ((cinner (x (r n) j) (V (r n) k) - cinner (V (r n) j) (x (r n) k)) * cnj (c' (r n) + c (r n))))
        \<longlonglongrightarrow> Re ((cinner (s j) (v k) - cinner (v j) (s k)) * cnj (cinner (s j) (s k) + cinner (s j) (s k)))"
      unfolding c_def c'_def by (intro tendsto_intros tendsto_cinner xs ys Vv)
    ultimately have "Re ((cinner (s j) (v k) - cinner (v j) (s k)) * cnj (cinner (s j) (s k) + cinner (s j) (s k))) = 0" by (simp add: tendsto_const_iff)
    with I show ?thesis unfolding cinner_commute[of "s k" "s j"] cinner_commute[of "v j" "s k"] by (simp add: complex_eq_iff algebra_simps)
  qed
  have "v k \<noteq> 0" for k
  proof
    assume "v k = 0"
    hence "(\<lambda>n. (norm (V (r n) k))\<^sup>2) \<longlonglongrightarrow> (norm (0 :: complex ^ 'd))\<^sup>2" using Vv[of k] by (intro tendsto_intros) simp
    moreover have "(\<lambda>n. (norm (V (r n) k))\<^sup>2) \<longlonglongrightarrow> 2 * (?D - 1) / ((?D + 1) * (1 + 1))"
      unfolding normV by (intro tendsto_intros tr nur) (use D in simp)
    ultimately have "(norm (0 :: complex ^ 'd))\<^sup>2 = 2 * (?D - 1) / ((?D + 1) * (1 + 1))" by (rule LIMSEQ_unique)
    thus False using D by simp
  qed
  moreover have "sic s" unfolding sic_def using un G by blast
  moreover have "sic_deformation s v" unfolding sic_deformation_def using sv sym by metis
  ultimately show ?thesis using r xs ys Vv unfolding V_def e_def by blast
qed

corollary limit_of_decompositions:
  fixes Rs :: "nat \<Rightarrow> (complex ^ 'd::finite ^ 'd) list"
  assumes K: "\<And>n. rank_one_kraus (depolarizing_map (t n)) (Rs n)" "\<And>n. length (Rs n) \<le> CARD('d) * CARD('d)"
    and t: "\<And>n. t n < 1" and lim: "t \<longlonglongrightarrow> 1" and d: "CARD('d) \<ge> 2"
  shows "\<exists>s v :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. sic s \<and> sic_deformation s v \<and> (\<forall>k. v k \<noteq> 0)"
proof -
  have "eventually (\<lambda>n. 0 < t n) sequentially" using order_tendstoD(1)[OF lim, of 0] by simp
  then obtain M where M: "\<And>n. n \<ge> M \<Longrightarrow> 0 < t n" unfolding eventually_sequentially by blast
  have "\<exists>x y :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. normal_decomposition (t (n + M)) x y" for n
  proof -
    have p: "0 < t (n + M)" using M by simp
    obtain x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd" where "square_decomposition (t (n + M)) x y" using square_decomposition_of_short_list[OF K] by blast
    moreover have "- 1 \<le> t (n + M) * real CARD('d)" using p by (simp add: order_trans[of _ 0])
    moreover have "t (n + M) \<noteq> 0" using p by simp
    ultimately show ?thesis using normal_decomposition_exists[OF _ _ t _ d] by blast
  qed
  then obtain x y :: "nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd" where "\<And>n. normal_decomposition (t (n + M)) (x n) (y n)" by metis
  hence "\<exists>r s v. strict_mono r \<and> sic s \<and> sic_deformation s v \<and> (\<forall>k. v k \<noteq> 0) \<and>
     (\<forall>k. (\<lambda>n. x (r n) k) \<longlonglongrightarrow> s k) \<and> (\<forall>k. (\<lambda>n. y (r n) k) \<longlonglongrightarrow> s k) \<and>
     (\<forall>k. (\<lambda>n. (1 / sqrt (1 - t (r n + M))) *\<^sub>R (x (r n) k - y (r n) k)) \<longlonglongrightarrow> v k)"
    by (rule limit_of_normal_decompositions[where t = "\<lambda>n. t (n + M)"]) (use M t LIMSEQ_ignore_initial_segment[OF lim, of M] d in simp_all)
  thus ?thesis by blast
qed

text \<open>If every SIC is nondegenerate, then the rank is larger than $d^2$ near $t=1$.\<close>

corollary rank_near_one:
  assumes nd: "\<And>s :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. sic s \<Longrightarrow> nondegenerate_sic s" and d: "CARD('d::finite) \<ge> 2"
  shows "\<exists>\<epsilon>>0. \<forall>t. 1 - \<epsilon> < t \<and> t < 1 \<longrightarrow> CARD('d) * CARD('d) < entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _)"
proof (rule ccontr)
  let ?r = "\<lambda>t. entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _)"
  assume neg: "\<not> ?thesis"
  have "\<exists>t. 1 - inverse (real (Suc n)) < t \<and> t < 1 \<and> ?r t \<le> CARD('d) * CARD('d)" for n
    using neg by (metis inverse_positive_iff_positive not_less of_nat_0_less_iff zero_less_Suc)
  then obtain t where t: "\<And>n. 1 - inverse (real (Suc n)) < t n" "\<And>n. t n < 1" "\<And>n. ?r (t n) \<le> CARD('d) * CARD('d)" by metis
  have lim: "t \<longlonglongrightarrow> 1"
  proof (rule tendsto_sandwich[of "\<lambda>n. 1 - inverse (real (Suc n))" _ _ "\<lambda>n. 1"])
    show "(\<lambda>n. 1 - inverse (real (Suc n))) \<longlonglongrightarrow> 1" using tendsto_diff[OF tendsto_const[of 1] LIMSEQ_inverse_real_of_nat] by simp
  qed (use t(1,2) in \<open>auto intro!: always_eventually less_imp_le\<close>)
  have "\<exists>Rs :: (complex ^ 'd ^ 'd) list. rank_one_kraus (depolarizing_map (t n)) Rs \<and> length Rs \<le> CARD('d) * CARD('d)" for n
  proof -
    have "0 \<le> t n" using t(1)[of n] inverse_le_1_iff[of "real (Suc n)"] by simp
    hence "- 1 \<le> t n * real CARD('d)" by (simp add: order_trans[of _ 0])
    from entanglement_breaking_rank_attained[OF this] t(2)[of n] t(3)[of n] show ?thesis by (metis less_imp_le)
  qed
  then obtain Rs :: "nat \<Rightarrow> (complex ^ 'd ^ 'd) list" where "\<And>n. rank_one_kraus (depolarizing_map (t n)) (Rs n)" "\<And>n. length (Rs n) \<le> CARD('d) * CARD('d)" by metis
  from limit_of_decompositions[OF this t(2) lim d] show False using nd unfolding nondegenerate_sic_def by blast
qed

text \<open>No family of decompositions converges to a nondegenerate SIC.\<close>

corollary no_limit_at_nondegenerate_sic:
  fixes x y :: "nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "\<And>n. normal_decomposition (t n) (x n) (y n)" and t: "\<And>n. 0 < t n" "\<And>n. t n < 1" and lim: "t \<longlonglongrightarrow> 1" and d: "CARD('d) \<ge> 2"
    and x: "\<And>k. (\<lambda>n. x n k) \<longlonglongrightarrow> s k"
  shows "\<not> nondegenerate_sic s"
proof
  assume nd: "nondegenerate_sic s"
  obtain r s' v where r: "strict_mono r" "sic_deformation s' v" "\<forall>k. v k \<noteq> 0" "\<forall>k. (\<lambda>n. x (r n) k) \<longlonglongrightarrow> s' k"
    using limit_of_normal_decompositions[OF N t lim d] by blast
  have "s' k = s k" for k
    using LIMSEQ_unique[OF r(4)[rule_format, of k]] LIMSEQ_subseq_LIMSEQ[OF x[of k] r(1)] by (simp add: o_def)
  hence "s' = s" by blast
  thus False using nd r(2,3) unfolding nondegenerate_sic_def by blast
qed

end
