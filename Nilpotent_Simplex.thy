theory Nilpotent_Simplex
  imports Simplex_Decompositions Rank_Lower_Bound
begin

section \<open>Simplices of nilpotent matrices\<close>

text \<open>The map $\Phi_{-1/d}$ has a decomposition with $d^2$ terms if and only if there are $d^2$ rank-one matrices of trace
zero and norm one with $\mathrm{Tr}(N_j^*N_k)=-\frac1{d^2-1}$ for $j\ne k$.\<close>

theorem square_decomposition_iff_simplex:
  assumes t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d::finite) \<ge> 2"
  shows "(\<exists>Rs :: (complex ^ 'd ^ 'd) list. length Rs = CARD('d) * CARD('d) \<and> rank_one_kraus (depolarizing_map t) Rs)
    \<longleftrightarrow> (\<exists>N :: 'd \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd. (\<forall>k. (\<exists>x y. N k = outer x y) \<and> trace (N k) = of_real (nu CARD('d) t)) \<and>
          (\<forall>j k. hs (N j) (N k) = (if j = k then 1 else of_real (tau CARD('d) t))))"
    (is "?l \<longleftrightarrow> ?r")
proof
  have D2: "2 \<le> real CARD('d)" using d by simp
  note b = parameter_bounds[OF t1 tl D2]
  assume ?r
  then obtain N :: "'d \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd" where N: "\<And>k. \<exists>x y. N k = outer x y" "\<And>k. trace (N k) = of_real (nu CARD('d) t)"
      "\<And>j k. hs (N j) (N k) = (if j = k then 1 else of_real (tau CARD('d) t))" by blast
  define R where "R k = sqrt ((real CARD('d) + t) / real CARD('d)) *\<^sub>R N k" for k
  obtain ms :: "('d \<times> 'd) list" where ms: "set ms = UNIV" "distinct ms" using finite_distinct_list[OF finite] by blast
  have "length (map R ms) = CARD('d) * CARD('d)" using distinct_card[OF ms(2)] ms(1) by simp
  moreover have "rank_one_kraus (depolarizing_map t) (map R ms)"
    unfolding rank_one_kraus_def
  proof (intro conjI ballI allI)
    fix M assume "M \<in> set (map R ms)"
    then obtain k where k: "M = R k" by auto
    obtain x y where "N k = outer x y" using N(1) by blast
    hence "M = outer (sqrt ((real CARD('d) + t) / real CARD('d)) *\<^sub>R x) y"
      by (simp add: k R_def outer_def vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"])
    thus "\<exists>x y. M = outer x y" by blast
  next
    fix X
    have "depolarizing_map t X = (\<Sum>m\<in>UNIV. R m ** X ** adj (R m))"
      unfolding R_def by (rule simplex_gives_decomposition[OF b(1) tl N(2,3)])
    thus "depolarizing_map t X = (\<Sum>M\<leftarrow>map R ms. M ** X ** adj M)"
      using sum_list_distinct_conv_sum_set[OF ms(2), of "\<lambda>m. R m ** X ** adj (R m)"] ms(1) by (simp add: o_def)
  qed
  ultimately show ?l by blast
next
  have D2: "2 \<le> real CARD('d)" using d by simp
  note b = parameter_bounds[OF t1 tl D2]
  assume ?l
  then obtain Rs :: "(complex ^ 'd ^ 'd) list" where Rs: "length Rs = CARD('d) * CARD('d)" "rank_one_kraus (depolarizing_map t) Rs" by blast
  obtain x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd" where "square_decomposition t x y"
    using square_decomposition_of_short_list[OF Rs(2)] Rs(1) by auto
  then obtain x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd" where N: "normal_decomposition t x y"
    using normal_decomposition_exists[OF _ t0 t1 tl d] by blast
  show ?r by (rule exI[of _ "\<lambda>k. outer (x k) (y k)"]) (use normal_decomposition_simplex[OF N] in blast)
qed

corollary square_decomposition_iff_nilpotent_simplex:
  assumes d: "CARD('d::finite) \<ge> 2"
  shows "(\<exists>Rs :: (complex ^ 'd ^ 'd) list. length Rs = CARD('d) * CARD('d) \<and> rank_one_kraus (depolarizing_map (- 1 / real CARD('d))) Rs)
    \<longleftrightarrow> (\<exists>N :: 'd \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd. (\<forall>k. (\<exists>x y. N k = outer x y) \<and> trace (N k) = 0) \<and>
          (\<forall>j k. hs (N j) (N k) = (if j = k then 1 else of_real (- 1 / ((real CARD('d))\<^sup>2 - 1)))))"
proof -
  let ?D = "real CARD('d)"
  have D: "?D \<ge> 2" using d by simp
  have D1: "?D\<^sup>2 - 1 > 0" 
  proof -
    have "(?D - 1) * (?D + 1) > 0" using D by (intro mult_pos_pos) simp_all
    thus ?thesis by (simp add: power2_eq_square algebra_simps)
  qed
  have t: "- 1 / ?D \<noteq> 0" "- 1 / ?D < 1" "- 1 \<le> - 1 / ?D * ?D" using D by (simp_all add: field_simps)
  have n: "nu ?D (- 1 / ?D) = 0" using D by (simp add: nu_def)
  have "?D + - 1 / ?D = (?D\<^sup>2 - 1) / ?D" using D by (simp add: field_simps power2_eq_square)
  hence "tau ?D (- 1 / ?D) = - 1 / ?D / ((?D\<^sup>2 - 1) / ?D)" unfolding tau_def by simp
  also have "\<dots> = - 1 / (?D\<^sup>2 - 1)" using D by simp
  finally have "tau ?D (- 1 / ?D) = - 1 / (?D\<^sup>2 - 1)" .
  with square_decomposition_iff_simplex[OF t d] show ?thesis unfolding n of_real_0 by (simp only:)
qed

end
