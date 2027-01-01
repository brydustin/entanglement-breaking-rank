theory Common_Eigenbasis
  imports Hermitian_Expansion Joint_Eigenbasis
begin

section \<open>A common eigenbasis\<close>

text \<open>For a normal decomposition there is an orthonormal basis of Hermitian matrices $B_i$,
with $B_0=I/\sqrt d$, such that for $i\ne0$ and every $k$ the numbers $\langle y_k,B_ix_k\rangle$ and
$\langle y_k,B_iy_k\rangle$ are fixed multiples of $\langle x_k,B_ix_k\rangle$.\<close>

subsection \<open>The Hermitian parts of $x_ky_k^*$\<close>

definition re_part :: "complex ^ 'd::finite \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd ^ 'd" where
  "re_part x y = (1 / 2) *\<^sub>R (outer x y + outer y x)"

definition im_part :: "complex ^ 'd::finite \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd ^ 'd" where
  "im_part x y = (\<chi> i j. - \<i> / 2 * (outer x y $ i $ j - outer y x $ i $ j))"

lemma adj_parts: "adj (re_part x y) = re_part x y" "adj (im_part x y) = im_part x y"
  by (simp_all add: re_part_def im_part_def adj_def outer_def vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"] algebra_simps)

lemma hs_parts:
  "hs A (re_part x y) = (hs A (outer x y) + hs A (outer y x)) / 2"
  "hs A (im_part x y) = - \<i> / 2 * (hs A (outer x y) - hs A (outer y x))"
  "hs (re_part x y) A = (hs (outer x y) A + hs (outer y x) A) / 2"
  "hs (im_part x y) A = \<i> / 2 * (hs (outer x y) A - hs (outer y x) A)"
  unfolding hs_def re_part_def im_part_def sum_divide_distrib sum_distrib_left sum.distrib[symmetric] sum_subtractf[symmetric]
  by (intro sum.cong refl, simp add: scaleR_conv_of_real[of _ "_ :: complex"] algebra_simps add_divide_distrib diff_divide_distrib)+

lemma hs_outer_parts: "hs A (outer x y) = hs A (re_part x y) + \<i> * hs A (im_part x y)"
  unfolding hs_parts by (simp add: algebra_simps add_divide_distrib diff_divide_distrib)

lemma normal_cross_relation:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
  shows "cinner (x j) (x k) * cinner (y k) (x j) = cinner (x k) (x j) * cinner (y j) (x k)"
proof (cases "j = k")
  case False
  let ?D = "real CARD('d)"
  have D2: "2 \<le> ?D" using d by simp
  note b = parameter_bounds[OF t1 tl D2]
  note R = normal_relations[OF N t0 b(2) b(1)] and ND = normal_decompositionD[OF N]
  define a v c c' where "a = cinner (x j) (x k)" and "v = cinner (y j) (y k)" and "c = cinner (x j) (y k)" and "c' = cinner (y j) (x k)"
  have 1: "a * cnj v = of_real (tau ?D t)" unfolding a_def v_def using ND(4)[OF False] by (simp add: cinner_commute[of "y k" "y j"])
  hence 2: "cnj a * v = of_real (tau ?D t)" by (metis complex_cnj_cnj complex_cnj_complex_of_real complex_cnj_mult)
  have 3: "a * v = of_real t * (c * c')" using R(1)[OF False] by (simp add: a_def v_def c_def c'_def)
  have "complex_of_real ((cmod c)\<^sup>2) = of_real (1 / (?D + t))" unfolding of_real_eq_iff c_def by (rule R(3)[OF False])
  hence 4: "c * cnj c = of_real (1 / (?D + t))" unfolding complex_norm_square .
  have "v * (a * cnj c) = of_real t * (c * cnj c) * c'" using 3 by algebra
  also have "\<dots> = of_real (tau ?D t) * c'" unfolding 4 by (simp add: tau_def)
  also have "\<dots> = v * (cnj a * c')" unfolding 2[symmetric] by simp
  finally have e: "v * (a * cnj c) = v * (cnj a * c')" .
  have "tau ?D t \<noteq> 0" using t0 b(1) by (simp add: tau_def)
  hence "v \<noteq> 0" using 1 by auto
  hence "a * cnj c = cnj a * c'" using e by simp
  thus ?thesis by (simp add: a_def c_def c'_def cinner_commute[of "y k" "x j"] cinner_commute[of "x k" "x j"])
qed simp

subsection \<open>Two commuting symmetric maps\<close>

definition re_map :: "real \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> complex ^ 'd ^ 'd" where
  "re_map t x y A = (\<Sum>k\<in>UNIV. dual_coeff t y k A *\<^sub>R re_part (x k) (y k))"

definition im_map :: "real \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> complex ^ 'd ^ 'd" where
  "im_map t x y A = (\<Sum>k\<in>UNIV. dual_coeff t y k A *\<^sub>R im_part (x k) (y k))"

lemma linear_scaleR_const: "linear f \<Longrightarrow> linear (\<lambda>A. f A *\<^sub>R M)" for f :: "'a::real_vector \<Rightarrow> real"
  by (rule linearI) (simp_all add: linear_add linear_scale scaleR_left_distrib)

lemma linear_maps: "linear (re_map t x y)" "linear (im_map t x y)"
  unfolding re_map_def[abs_def] im_map_def[abs_def]
  by (intro linear_compose_sum ballI linear_scaleR_const linear_dual_coeff)+

lemma adj_sum_scaleR:
  assumes "\<And>k. adj (M k) = M k"
  shows "adj (\<Sum>k\<in>UNIV. c k *\<^sub>R M k) = (\<Sum>k\<in>UNIV. c k *\<^sub>R M k)"
proof -
  have "c k *\<^sub>R M k \<in> {A. adj A = A}" for k by (rule subspace_scale[OF subspace_hermitian]) (simp add: assms)
  hence "(\<Sum>k\<in>UNIV. c k *\<^sub>R M k) \<in> {A. adj A = A}" by (intro subspace_sum[OF subspace_hermitian])
  thus ?thesis by simp
qed

lemma adj_maps: "adj (re_map t x y A) = re_map t x y A" "adj (im_map t x y A) = im_map t x y A"
  unfolding re_map_def im_map_def by (rule adj_sum_scaleR, rule adj_parts)+

lemma double_expansion:
  assumes "\<And>j k. M j \<bullet> N' k = M' j \<bullet> N k"
  shows "(\<Sum>j\<in>J. a j *\<^sub>R M j) \<bullet> (\<Sum>k\<in>K. b k *\<^sub>R N' k) = (\<Sum>j\<in>J. a j *\<^sub>R M' j) \<bullet> (\<Sum>k\<in>K. b k *\<^sub>R N k)"
  unfolding inner_sum_left inner_sum_right inner_scaleR_left inner_scaleR_right assms ..

lemma maps_symmetric:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
    and A: "adj A = A" and B: "adj B = B"
  shows "A \<bullet> re_map t x y B = re_map t x y A \<bullet> B" and "A \<bullet> im_map t x y B = im_map t x y A \<bullet> B"
    and "re_map t x y A \<bullet> im_map t x y B = im_map t x y A \<bullet> re_map t x y B"
proof -
  have D2: "2 \<le> real CARD('d)" using d by simp
  note b = parameter_bounds[OF t1 tl D2]
  note E = hermitian_expansion[OF N b(1) t0]
  note c = normal_cross_relation[OF N t0 t1 tl d]
  note ND = normal_decompositionD[OF N]
  have c2: "cinner (x j) (y k) * cinner (x k) (x j) = cinner (x j) (x k) * cinner (x k) (y j)" for j k
  proof -
    have "cnj (cinner (x k) (x j)) = cinner (x j) (x k)" "cnj (cinner (x j) (x k)) = cinner (x k) (x j)"
      "cnj (cinner (y k) (x j)) = cinner (x j) (y k)" "cnj (cinner (y j) (x k)) = cinner (x k) (y j)" by (simp_all add: cinner_commute[symmetric])
    thus ?thesis using arg_cong[OF c[of j k], of cnj] by (simp add: mult.commute)
  qed
  have 1: "outer (x j) (x j) \<bullet> re_part (x k) (y k) = re_part (x j) (y j) \<bullet> outer (x k) (x k)" for j k
    unfolding inner_hs hs_parts hs_outer_outer c[of j k] c2[of j k] by (simp add: algebra_simps)
  have 2: "outer (x j) (x j) \<bullet> im_part (x k) (y k) = im_part (x j) (y j) \<bullet> outer (x k) (x k)" for j k
    unfolding inner_hs hs_parts hs_outer_outer c[of j k] c2[of j k] by (simp add: algebra_simps)
  have r: "cinner (x j) (x k) * cinner (y k) (y j) \<in> \<real>" "cinner (y j) (y k) * cinner (x k) (x j) \<in> \<real>" for j k
  proof -
    show a: "cinner (x j) (x k) * cinner (y k) (y j) \<in> \<real>" for j k by (cases "j = k") (simp_all add: ND)
    show "cinner (y j) (y k) * cinner (x k) (x j) \<in> \<real>" using a[of k j] by (simp add: mult.commute)
  qed
  have 3: "re_part (x j) (y j) \<bullet> im_part (x k) (y k) = im_part (x j) (y j) \<bullet> re_part (x k) (y k)" for j k
  proof -
    have e: "Re (- \<i> / 2 * ((p + q) / 2 - (r + s) / 2)) = Re ((\<i> / 2 * (p - q) + \<i> / 2 * (r - s)) / 2)" if "Im p = 0" "Im s = 0" for p q r s
      using that by (simp add: field_simps)
    show ?thesis
      unfolding inner_hs hs_parts hs_outer_outer
      by (rule e) (use r[of j k] in \<open>simp_all only: complex_is_Real_iff\<close>)
  qed
  show "A \<bullet> re_map t x y B = re_map t x y A \<bullet> B"
    by (subst (1) E[OF A], subst (2) E[OF B], unfold re_map_def, rule double_expansion, rule 1)
  show "A \<bullet> im_map t x y B = im_map t x y A \<bullet> B"
    by (subst (1) E[OF A], subst (2) E[OF B], unfold im_map_def, rule double_expansion, rule 2)
  show "re_map t x y A \<bullet> im_map t x y B = im_map t x y A \<bullet> re_map t x y B"
    unfolding re_map_def im_map_def by (rule double_expansion, rule 3)
qed

lemma maps_commute:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
    and A: "adj A = A"
  shows "re_map t x y (im_map t x y A) = im_map t x y (re_map t x y A)"
proof -
  note S = maps_symmetric[OF N t0 t1 tl d]
  let ?f = "re_map t x y" and ?g = "im_map t x y"
  define B where "B = ?f (?g A) - ?g (?f A)"
  have B: "adj B = B" using subspace_diff[OF subspace_hermitian] adj_maps unfolding B_def by blast
  have "B \<bullet> ?f (?g A) = ?f B \<bullet> ?g A" by (rule S(1)[OF B adj_maps(2)])
  also have "\<dots> = ?g B \<bullet> ?f A" by (rule S(3)[OF B A])
  also have "\<dots> = B \<bullet> ?g (?f A)" by (rule S(2)[OF B adj_maps(1), symmetric])
  finally have "B \<bullet> B = 0" unfolding B_def by (simp add: inner_diff_right)
  thus ?thesis by (simp add: B_def)
qed

end
