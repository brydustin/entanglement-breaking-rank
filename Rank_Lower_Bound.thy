theory Rank_Lower_Bound
  imports Hermitian_Expansion
begin

section \<open>At least $d^2$ terms\<close>

text \<open>For $t\ne-\frac1d$ no list of fewer than $d^2$ rank-one Kraus operators gives $\Phi_t$.\<close>

lemma orthogonal_matrix_exists:
  fixes Ms :: "(complex ^ 'd::finite ^ 'd) list"
  assumes l: "length Ms < CARD('d) * CARD('d)"
  shows "\<exists>A. A \<noteq> 0 \<and> (\<forall>M\<in>set Ms. hs M A = 0)"
proof -
  let ?i = "\<lambda>M :: complex ^ 'd ^ 'd. (\<chi> i j. \<i> * M $ i $ j)"
  let ?S = "set Ms \<union> ?i ` set Ms"
  have "card ?S \<le> card (set Ms) + card (?i ` set Ms)" by (rule card_Un_le)
  also have "\<dots> \<le> length Ms + length Ms" by (intro add_mono card_length order_trans[OF card_image_le card_length] finite_set)
  finally have "dim ?S < DIM(complex ^ 'd ^ 'd)" using l dim_le_card'[of ?S] by simp
  then obtain A where A: "A \<noteq> 0" and o: "\<And>y. y \<in> span ?S \<Longrightarrow> orthogonal A y" using orthogonal_to_subspace_exists by blast
  have "hs M A = 0" if "M \<in> set Ms" for M
  proof -
    have "M \<bullet> A = 0" "?i M \<bullet> A = 0" using o[OF span_base, of M] o[OF span_base, of "?i M"] that by (auto simp: orthogonal_def inner_commute)
    moreover have "hs (?i M) A = - \<i> * hs M A" using hs_scale_left[of \<i> M A] by simp
    ultimately show ?thesis unfolding inner_hs by (simp add: complex_eq_iff)
  qed
  thus ?thesis using A by blast
qed

lemma sum_list_hs: "(\<Sum>R\<leftarrow>Rs. F R * hs (G R) A) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (\<Sum>R\<leftarrow>Rs. F R * cnj (G R $ i $ j)) * A $ i $ j)"
  by (induction Rs) (simp_all add: hs_def distrib_right sum.distrib sum_distrib_left mult.assoc)

theorem at_least_square_terms:
  fixes Rs :: "(complex ^ 'd::finite ^ 'd) list"
  assumes K: "rank_one_kraus (depolarizing_map t) Rs" and t: "1 + t * real CARD('d) \<noteq> 0"
  shows "CARD('d) * CARD('d) \<le> length Rs"
proof (rule ccontr)
  assume "\<not> ?thesis"
  hence "length Rs < CARD('d) * CARD('d)" by simp
  then obtain A where A: "A \<noteq> 0" and o: "\<And>R. R \<in> set Rs \<Longrightarrow> hs R A = 0" using orthogonal_matrix_exists by blast
  have e: "A $ i $ l + (if i = l then of_real t * trace A else 0) = 0" for i l
  proof -
    have "(\<Sum>R\<leftarrow>Rs. R $ i $ l * hs R A) = (\<Sum>R\<leftarrow>Rs. 0)" by (rule arg_cong[of _ _ sum_list], rule map_cong[OF refl]) (simp add: o)
    hence "0 = (\<Sum>k\<in>UNIV. \<Sum>j\<in>UNIV. ((if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0)) * A $ k $ j)"
      unfolding sum_list_hs rank_one_kraus_entries[OF K] by simp
    also have "\<dots> = (\<Sum>k\<in>UNIV. \<Sum>j\<in>UNIV. (if j = l then (if i = k then A $ k $ j else 0) else 0) + (if j = k then (if i = l then of_real t * A $ k $ j else 0) else 0))"
      by (intro sum.cong refl) (simp add: algebra_simps)
    also have "\<dots> = A $ i $ l + (if i = l then of_real t * trace A else 0)"
      unfolding sum.distrib by (simp add: trace_def sum_distrib_left)
    finally show ?thesis by simp
  qed
  have "0 = (\<Sum>i\<in>UNIV. A $ i $ i + of_real t * trace A)" using e[of i i for i] by simp
  also have "\<dots> = of_real (1 + t * real CARD('d)) * trace A" unfolding sum.distrib by (simp add: trace_def algebra_simps)
  finally have "complex_of_real (1 + t * real CARD('d)) = 0 \<or> trace A = 0" by (simp only: mult_eq_0_iff[symmetric])
  hence "trace A = 0" using t by (simp only: of_real_eq_0_iff) blast
  hence "A $ i $ l = 0" for i l using e[of i l] by (simp split: if_splits)
  hence "A = 0" by (simp add: vec_eq_iff)
  thus False using A by simp
qed

text \<open>For $t\ne0$ and $t\ne-d$ the map $A\mapsto\mathrm{Tr}(A)I+tA$ is injective, which also gives $d^2$ terms.\<close>

theorem at_least_square_terms_nonzero:
  fixes Rs :: "(complex ^ 'd::finite ^ 'd) list"
  assumes K: "rank_one_kraus (depolarizing_map t) Rs" and t: "t \<noteq> 0" "real CARD('d) + t \<noteq> 0"
  shows "CARD('d) * CARD('d) \<le> length Rs"
proof (rule ccontr)
  assume "\<not> ?thesis"
  hence l: "length Rs < CARD('d) * CARD('d)" by simp
  have "\<forall>R\<in>set Rs. \<exists>x y. R = outer x y" using K by (simp add: rank_one_kraus_def)
  then obtain v where v: "\<And>R. R \<in> set Rs \<Longrightarrow> \<exists>y. R = outer (v R) y" by metis
  obtain A where A: "A \<noteq> 0" and o: "\<And>R. R \<in> set Rs \<Longrightarrow> hs (outer (v R) (v R)) A = 0"
    using orthogonal_matrix_exists[of "map (\<lambda>R. outer (v R) (v R)) Rs"] l by auto
  have e: "(if i = j then trace A else 0) + of_real t * A $ i $ j = 0" for i j
  proof -
    have z: "(\<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. R $ l $ j * cnj (R $ k $ i) * A $ k $ l) = 0" if R: "R \<in> set Rs" for R
    proof -
      obtain y where y: "R = outer (v R) y" using v[OF R] by blast
      have "R $ l $ j * cnj (R $ k $ i) = v R $ l * cnj (y $ j) * (cnj (v R $ k) * y $ i)" for k l
        by (subst (1 2) y) (simp add: outer_def)
      hence "(\<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. R $ l $ j * cnj (R $ k $ i) * A $ k $ l) = cnj (y $ j) * y $ i * hs (outer (v R) (v R)) A"
        unfolding hs_def sum_distrib_left by (intro sum.cong refl) (simp add: outer_def mult_ac)
      thus ?thesis using o[OF R] by simp
    qed
    have sw: "(\<Sum>R\<leftarrow>Ss. \<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. R $ l $ j * cnj (R $ k $ i) * A $ k $ l) = (\<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. (\<Sum>R\<leftarrow>Ss. R $ l $ j * cnj (R $ k $ i)) * A $ k $ l)" for Ss :: "(complex ^ 'd ^ 'd) list"
      by (induction Ss) (simp_all add: distrib_right sum.distrib)
    have "(\<Sum>R\<leftarrow>Rs. \<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. R $ l $ j * cnj (R $ k $ i) * A $ k $ l) = (\<Sum>R\<leftarrow>Rs. 0)"
      by (rule arg_cong[of _ _ sum_list], rule map_cong[OF refl]) (rule z)
    hence "0 = (\<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. ((if l = k \<and> i = j then 1 else 0) + of_real t * (if l = j \<and> i = k then 1 else 0)) * A $ k $ l)"
      unfolding sw rank_one_kraus_entries[OF K] by simp
    also have "\<dots> = (\<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. (if l = k then (if i = j then A $ k $ l else 0) else 0) + (if l = j then (if i = k then of_real t * A $ k $ l else 0) else 0))"
      by (intro sum.cong refl) (simp add: algebra_simps)
    also have "\<dots> = (if i = j then trace A else 0) + of_real t * A $ i $ j"
      unfolding sum.distrib by (simp add: trace_def)
    finally show ?thesis by simp
  qed
  have "0 = (\<Sum>i\<in>UNIV. trace A + of_real t * A $ i $ i)" using e[of i i for i] by simp
  also have "\<dots> = of_nat CARD('d) * trace A + of_real t * trace A" unfolding sum.distrib sum_distrib_left[symmetric] by (simp add: trace_def)
  also have "\<dots> = of_real (real CARD('d) + t) * trace A" by (simp add: distrib_right)
  finally have "complex_of_real (real CARD('d) + t) = 0 \<or> trace A = 0" by (simp only: mult_eq_0_iff[symmetric])
  hence "trace A = 0" using t(2) by (simp only: of_real_eq_0_iff) blast
  hence "A $ i $ j = 0" for i j using e[of i j] t(1) by (simp split: if_splits)
  hence "A = 0" by (simp add: vec_eq_iff)
  thus False using A by simp
qed

corollary square_le_entanglement_breaking_rank:
  fixes Rs :: "(complex ^ 'd::finite ^ 'd) list"
  assumes "rank_one_kraus (depolarizing_map t) Rs" and "t \<noteq> 0 \<or> 1 + t * real CARD('d) \<noteq> 0" and "real CARD('d) + t > 0"
  shows "CARD('d) * CARD('d) \<le> length Rs"
  using at_least_square_terms[OF assms(1)] at_least_square_terms_nonzero[OF assms(1)] assms(2,3) by fastforce

lemma entanglement_breaking_rank_square:
  fixes Rs :: "(complex ^ 'd::finite ^ 'd) list"
  assumes "rank_one_kraus (depolarizing_map t) Rs" and "length Rs = CARD('d) * CARD('d)" and t: "real CARD('d) + t > 0"
  shows "entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _) = CARD('d) * CARD('d)"
  unfolding entanglement_breaking_rank_def
proof (rule Least_equality)
  show "\<exists>Rs :: (complex ^ 'd ^ 'd) list. length Rs = CARD('d) * CARD('d) \<and> rank_one_kraus (depolarizing_map t) Rs" using assms by blast
next
  fix m assume "\<exists>Rs :: (complex ^ 'd ^ 'd) list. length Rs = m \<and> rank_one_kraus (depolarizing_map t) Rs"
  then obtain Rs :: "(complex ^ 'd ^ 'd) list" where "length Rs = m" "rank_one_kraus (depolarizing_map t) Rs" by blast
  thus "CARD('d) * CARD('d) \<le> m" using square_le_entanglement_breaking_rank[of t Rs] t by fastforce
qed

end
