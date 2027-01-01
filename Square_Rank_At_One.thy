theory Square_Rank_At_One
  imports Sic_Dimension_Four
begin

section \<open>At $t=1$ the rank is $d^2$ if and only if a SIC exists\<close>

text \<open>For $t=1$ the sum of $|x_iy_j-x_jy_i|^2$ over all terms is $0$, so every $y_k$ is a multiple of $x_k$.
The overlaps then follow from the trace relation.\<close>

theorem sic_from_square_decomposition:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes dec: "square_decomposition 1 x y"
  shows "sic (\<lambda>k. (1 / norm (x k)) *\<^sub>R x k)"
proof -
  let ?d = "real CARD('d)"
  have sym: "x m $ i * y m $ j = x m $ j * y m $ i" for m i j
  proof (cases "i = j")
    case False
    define a where "a m = x m $ i * y m $ j - x m $ j * y m $ i" for m
    have "(\<Sum>m\<in>UNIV. a m * cnj (a m)) =
        (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ i) * (y m $ j * cnj (y m $ j))) - (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ j) * (y m $ j * cnj (y m $ i)))
        - (\<Sum>m\<in>UNIV. x m $ j * cnj (x m $ i) * (y m $ i * cnj (y m $ j))) + (\<Sum>m\<in>UNIV. x m $ j * cnj (x m $ j) * (y m $ i * cnj (y m $ i)))"
      unfolding sum_subtractf[symmetric] sum.distrib[symmetric] a_def by (intro sum.cong refl) (simp add: algebra_simps)
    also have "\<dots> = 0" unfolding square_decompositionD[OF dec] using False by simp
    finally have "(\<Sum>m\<in>UNIV. (cmod (a m))\<^sup>2) = 0" unfolding complex_norm_square[symmetric] of_real_sum[symmetric] of_real_eq_0_iff .
    hence "\<forall>m. a m = 0" by (simp add: sum_nonneg_eq_0_iff)
    hence "a m = 0" by blast
    thus ?thesis by (simp add: a_def)
  qed simp
  have rel: "of_real (?d + 1) * (cinner (y m) (x m') * cinner (x m') (y m))
      = cinner (y m) (y m) * cinner (x m') (x m') + (if m = m' then of_real (?d + 1) else 0)" for m m'
    using trace_relation[OF dec, of m m'] by (simp add: add_nonneg_eq_0_iff)
  have x0: "x m \<noteq> 0" and y0: "y m \<noteq> 0" for m
  proof -
    have "x m \<noteq> 0 \<and> y m \<noteq> 0"
    proof (rule ccontr)
      assume "\<not> ?thesis"
      hence z: "cinner (y m) (x m) = 0" "cinner (y m) (y m) * cinner (x m) (x m) = 0" by (auto simp: cinner_def)
      hence "complex_of_real (?d + 1) = 0" using rel[of m m] unfolding z by (simp only: mult_zero_left mult_zero_right add_0_left if_True simp_thms)
      thus False unfolding of_real_eq_0_iff by linarith
    qed
    thus "x m \<noteq> 0" "y m \<noteq> 0" by blast+
  qed
  have "\<exists>c. y m = c *s x m" for m
  proof -
    obtain j where j: "x m $ j \<noteq> 0" using x0[of m] by (auto simp: vec_eq_iff)
    have "y m $ i = (y m $ j / x m $ j) * x m $ i" for i
    proof -
      have "(y m $ j / x m $ j) * x m $ i = (x m $ i * y m $ j) / x m $ j" by simp
      also have "\<dots> = y m $ i" unfolding sym[of m i j] using j by simp
      finally show ?thesis ..
    qed
    hence "y m = (y m $ j / x m $ j) *s x m" unfolding vec_eq_iff vector_smult_component by blast
    thus ?thesis by (rule exI)
  qed
  then obtain c where c: "\<And>m. y m = c m *s x m" by metis
  have c0: "c m \<noteq> 0" for m using y0[of m] c[of m] by auto
  have over: "(?d + 1) * (cmod (cinner (x m) (x m')))\<^sup>2 = (norm (x m))\<^sup>2 * (norm (x m'))\<^sup>2" if "m \<noteq> m'" for m m'
  proof -
    have l: "cinner (c m *s u) v = cnj (c m) * cinner u v" "cinner u (c m *s v) = c m * cinner u v" for u v :: "complex ^ 'd"
      unfolding cinner_def sum_distrib_left by (auto intro!: sum.cong simp: mult_ac)
    have "(cnj (c m) * c m) * (of_real (?d + 1) * (cinner (x m) (x m') * cinner (x m') (x m)))
        = (cnj (c m) * c m) * (cinner (x m) (x m) * cinner (x m') (x m'))"
      using rel[of m m'] that unfolding c[of m] l by (simp add: mult_ac)
    hence "of_real (?d + 1) * (cinner (x m) (x m') * cinner (x m') (x m)) = cinner (x m) (x m) * cinner (x m') (x m')"
      using c0[of m] by (simp only: mult_cancel_left mult_eq_0_iff complex_cnj_zero_iff) blast
    hence "complex_of_real ((?d + 1) * (cmod (cinner (x m) (x m')))\<^sup>2) = of_real ((norm (x m))\<^sup>2 * (norm (x m'))\<^sup>2)"
      unfolding of_real_mult complex_norm_square cinner_commute[of "x m'" "x m"] cinner_self_norm .
    thus ?thesis unfolding of_real_eq_iff .
  qed
  have unit: "cinner ((1 / norm (x k)) *\<^sub>R x k) ((1 / norm (x k)) *\<^sub>R x k) = 1" for k
    unfolding cinner_self_norm using x0[of k] by simp
  have "(cmod (cinner ((1 / norm (x j)) *\<^sub>R x j) ((1 / norm (x k)) *\<^sub>R x k)))\<^sup>2 = 1 / (?d + 1)" if "j \<noteq> k" for j k
  proof -
    have n: "norm (x j) \<noteq> 0" "norm (x k) \<noteq> 0" "?d + 1 \<noteq> 0" using x0 by (simp_all add: add_nonneg_eq_0_iff)
    have "(cmod (cinner ((1 / norm (x j)) *\<^sub>R x j) ((1 / norm (x k)) *\<^sub>R x k)))\<^sup>2
        = (cmod (cinner (x j) (x k)))\<^sup>2 / ((norm (x j))\<^sup>2 * (norm (x k))\<^sup>2)"
      unfolding cinner_scaled norm_mult norm_of_real by (simp add: power_mult_distrib power_divide)
    also have "\<dots> = 1 / (?d + 1)"
    proof -
      have "(?d + 1) * (cmod (cinner (x j) (x k)))\<^sup>2 \<noteq> 0" unfolding over[OF that] using n by simp
      thus ?thesis unfolding over[OF that, symmetric] by simp
    qed
    finally show ?thesis .
  qed
  thus ?thesis unfolding sic_def using unit by blast
qed

theorem square_rank_iff_sic:
  "entanglement_breaking_rank (depolarizing_map 1 :: complex ^ 'd ^ 'd::finite \<Rightarrow> _) = CARD('d) * CARD('d)
    \<longleftrightarrow> (\<exists>s :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. sic s)"
proof
  assume r: "entanglement_breaking_rank (depolarizing_map 1 :: complex ^ 'd ^ 'd \<Rightarrow> _) = CARD('d) * CARD('d)"
  have "- 1 \<le> 1 * real CARD('d)" by (rule order_trans[of _ 0]) simp_all
  from entanglement_breaking_rank_attained[OF this] obtain Rs :: "(complex ^ 'd ^ 'd) list"
    where "length Rs = CARD('d) * CARD('d)" "rank_one_kraus (depolarizing_map 1) Rs" unfolding r by auto
  then obtain x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd" where "square_decomposition 1 x y"
    using square_decomposition_of_short_list[of 1 Rs] by auto
  thus "\<exists>s :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. sic s" using sic_from_square_decomposition by blast
qed (use square_rank_from_sic in blast)

end
