theory Eigenbasis_Relations
  imports Common_Eigenbasis
begin

section \<open>The relations in a common eigenbasis\<close>

lemma inner_expansion:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and dt: "real CARD('d) + t > 0" and t0: "t \<noteq> 0" and A: "adj A = A"
  shows "A \<bullet> B = (\<Sum>k\<in>UNIV. dual_coeff t y k A * (outer (x k) (x k) \<bullet> B))"
  by (subst hermitian_expansion[OF N dt t0 A]) (simp add: inner_sum_left)

lemma one_inner: "mat 1 \<bullet> A = Re (trace A)" for A :: "complex ^ 'd::finite ^ 'd"
  unfolding inner_hs hs_one ..

lemma trace_hermitian: "trace A = of_real (Re (trace A))" if "adj A = A"
  using hs_hermitian[OF _ that, of "mat 1"] unfolding hs_one one_inner by (simp add: adj_def mat_def vec_eq_iff)

lemma hs_outer_self: "cinner u (A *v u) = of_real (A \<bullet> outer u u)" if "adj A = A"
  unfolding hs_outer[OF that, symmetric] by (rule hs_hermitian[OF that adj_outer])

lemma maps_one:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
  shows "re_map t x y (mat 1) = nu CARD('d) t *\<^sub>R mat 1" and "im_map t x y (mat 1) = 0"
proof -
  let ?D = "real CARD('d)"
  have D2: "2 \<le> ?D" using d by simp
  note b = parameter_bounds[OF t1 tl D2]
  have e: "dual_coeff t y k (mat 1) = 1 / ?D" for k
  proof -
    have "trace (mat 1 :: complex ^ 'd ^ 'd) = of_real ?D" by (simp add: trace_def mat_def)
    hence "dual_coeff t y k (mat 1) = (?D + t) / (?D * t) - ?D / (?D * t)"
      unfolding dual_coeff_def matrix_vector_mul_lid normal_decompositionD(2)[OF N] by simp
    thus ?thesis unfolding diff_divide_distrib[symmetric] using t0 by simp
  qed
  have xy: "(\<Sum>m\<in>UNIV. outer (x m) (y m) $ i $ j) = (if i = j then of_real (?D * nu ?D t) else 0)" for i j
    unfolding outer_def vec_lambda_beta by (rule sum_x_y[OF N b(1) tl])
  have yx: "(\<Sum>m\<in>UNIV. outer (y m) (x m) $ i $ j) = (if i = j then of_real (?D * nu ?D t) else 0)" for i j
    unfolding outer_def vec_lambda_beta by (rule sum_y_x[OF N b(1) tl])
  have "re_map t x y (mat 1) $ i $ j = (nu ?D t *\<^sub>R mat 1) $ i $ j" for i j
  proof -
    have "re_map t x y (mat 1) $ i $ j = (\<Sum>m\<in>UNIV. of_real (1 / (2 * ?D)) * (outer (x m) (y m) $ i $ j + outer (y m) (x m) $ i $ j))"
      unfolding re_map_def e re_part_def by (simp add: scaleR_conv_of_real[of _ "_ :: complex"] mult.commute)
    also have "\<dots> = of_real (1 / (2 * ?D)) * ((if i = j then of_real (?D * nu ?D t) else 0) + (if i = j then of_real (?D * nu ?D t) else 0))"
      unfolding sum_distrib_left[symmetric] sum.distrib xy yx ..
    finally show ?thesis using D2 by (simp add: mat_def scaleR_conv_of_real[of _ "_ :: complex"])
  qed
  thus "re_map t x y (mat 1) = nu ?D t *\<^sub>R mat 1" by (simp add: vec_eq_iff)
  have "im_map t x y (mat 1) $ i $ j = 0" for i j
  proof -
    have "im_map t x y (mat 1) $ i $ j = (\<Sum>m\<in>UNIV. of_real (1 / ?D) * (- \<i> / 2) * (outer (x m) (y m) $ i $ j - outer (y m) (x m) $ i $ j))"
      unfolding im_map_def e im_part_def by (simp add: scaleR_conv_of_real[of _ "_ :: complex"])
    also have "\<dots> = 0" unfolding sum_distrib_left[symmetric] sum_subtractf xy yx by simp
    finally show ?thesis .
  qed
  thus "im_map t x y (mat 1) = 0" by (simp add: vec_eq_iff)
qed

lemma dual_coeff_x:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
  shows "dual_coeff t y j (outer (x k) (x k)) = (if j = k then 1 else 0)"
proof -
  let ?D = "real CARD('d)" and ?X = "\<lambda>k. outer (x k) (x k)"
  have D2: "2 \<le> ?D" using d by simp
  note b = parameter_bounds[OF t1 tl D2]
  note ND = normal_decompositionD[OF N]
  have "cinner (y j) (?X k *v y j) = of_real ((cmod (cinner (y j) (x k)))\<^sup>2)"
    using hs_outer[where A = "outer (x k) (x k)" and u = "y j" and v = "y j", OF adj_outer] unfolding hs_outer_outer complex_norm_square by (simp add: cinner_commute[of "y j" "x k"] mult.commute)
  moreover have "trace (?X k) = 1" using ND(1)[of k] by (simp add: trace_def outer_def cinner_def mult.commute)
  moreover have "(cmod (cinner (y j) (x k)))\<^sup>2 = (if j = k then (1 + t * ?D) / (?D + t) else 1 / (?D + t))"
  proof (cases "j = k")
    case True
    have "0 \<le> (1 + t * ?D) / (?D + t)" using b(1) tl by simp
    thus ?thesis unfolding True ND(3) by (simp add: nu_def)
  qed (use normal_relations(2)[OF N t0 b(2) b(1)] in simp)
  moreover have "(?D + t) / (?D * t) * (n / (?D + t)) = n / (?D * t)" for n using b(1) by simp
  moreover have "(1 + t * ?D) / (?D * t) - 1 / (?D * t) = 1" unfolding diff_divide_distrib[symmetric] using t0 D2 by simp
    moreover have "?D + t \<noteq> 0" using b(1) by simp
    ultimately show ?thesis unfolding dual_coeff_def by simp
qed

lemma eigen_relations:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
    and B: "adj B = B" "trace B = 0" "B \<noteq> 0" and f: "re_map t x y B = \<alpha> *\<^sub>R B" and g: "im_map t x y B = \<beta> *\<^sub>R B"
  defines "l \<equiv> Complex \<alpha> \<beta>" and "r \<equiv> \<lambda>k. cinner (x k) (B *v x k)"
  shows "l \<noteq> 0" and "cinner (y k) (B *v x k) = l * r k" and "cinner (y k) (B *v y k) = of_real (t * (cmod l)\<^sup>2) * r k"
    and "(\<Sum>k\<in>UNIV. r k) = 0"
    and "adj A = A \<Longrightarrow> (\<Sum>k\<in>UNIV. cinner (x k) (A *v x k) * r k) = of_real (real CARD('d) / (real CARD('d) + t) / (cmod l)\<^sup>2) * hs A B"
proof -
  let ?D = "real CARD('d)" and ?e = "\<lambda>k. dual_coeff t y k B" and ?X = "\<lambda>k. outer (x k) (x k)"
  have D2: "2 \<le> ?D" using d by simp
  note b = parameter_bounds[OF t1 tl D2]
  note S = maps_symmetric[OF N t0 t1 tl d] and ND = normal_decompositionD[OF N]
  have one: "adj (mat 1 :: complex ^ 'd ^ 'd) = mat 1" by (simp add: adj_def mat_def vec_eq_iff)
  note dX = dual_coeff_x[OF N t0 t1 tl d]
  have mX: "re_map t x y (?X k) = re_part (x k) (y k)" "im_map t x y (?X k) = im_part (x k) (y k)" for k
    unfolding re_map_def im_map_def dX by (simp_all add: if_distrib[of "\<lambda>c. c *\<^sub>R _"] cong: if_cong)
  have rk: "r k = of_real (B \<bullet> ?X k)" for k unfolding r_def by (rule hs_outer_self[OF B(1)])
  have "hs B (outer (x k) (y k)) = of_real (B \<bullet> re_part (x k) (y k)) + \<i> * of_real (B \<bullet> im_part (x k) (y k))" for k
    unfolding hs_outer_parts[of B] hs_hermitian[OF B(1) adj_parts(1)] hs_hermitian[OF B(1) adj_parts(2)] ..
  hence hW: "hs B (outer (x k) (y k)) = l * r k" for k
    unfolding mX[symmetric] S(1,2)[OF B(1) adj_outer] f g rk l_def by (simp add: complex_eq_iff)
  show 1: "cinner (y k) (B *v x k) = l * r k" for k using hW[of k] unfolding hs_outer[OF B(1)] .
  have tr: "(\<Sum>k\<in>UNIV. ?e k) = 0"
  proof -
    have "?X k \<bullet> mat 1 = 1" for k using ND(1)[of k] unfolding inner_commute[of _ "mat 1"] one_inner by (simp add: trace_def outer_def cinner_def mult.commute)
    hence "B \<bullet> mat 1 = (\<Sum>k\<in>UNIV. ?e k)" using inner_expansion[OF N b(1) t0 B(1), of "mat 1"] by simp
    thus ?thesis using one_inner[of B] B(2) by (simp add: inner_commute)
  qed
  have LB: "(\<Sum>j\<in>UNIV. of_real (?e j) * hs (outer (x j) (y j)) M) = cnj l * hs B M" for M
  proof -
    have "(\<Sum>j\<in>UNIV. of_real (?e j) * hs (outer (x j) (y j)) M) = hs (re_map t x y B) M - \<i> * hs (im_map t x y B) M"
      unfolding re_map_def im_map_def hs_sum_left[OF finite] sum_distrib_left sum_subtractf[symmetric] hs_parts
      by (intro sum.cong refl) (simp add: field_simps)
    also have "\<dots> = cnj l * hs B M"
      unfolding f g hs_def sum_distrib_left sum_subtractf[symmetric] l_def by (intro sum.cong refl) (simp add: complex_eq_iff algebra_simps)
    finally show ?thesis .
  qed
  have t': "1 - tau ?D t = ?D / (?D + t)" unfolding tau_def using b(1) by (simp add: field_simps)
  have er: "(cmod l)\<^sup>2 * (B \<bullet> ?X k) = ?D / (?D + t) * ?e k" for k
  proof -
    have h: "hs (outer (x j) (y j)) (outer (x k) (y k)) = of_real (tau ?D t + (if j = k then 1 - tau ?D t else 0))" for j
      unfolding hs_outer_outer using ND(4)[of j k] by (cases "j = k") (simp_all add: ND)
    have "cnj l * (l * r k) = (\<Sum>j\<in>UNIV. of_real (?e j) * hs (outer (x j) (y j)) (outer (x k) (y k)))"
      unfolding LB hW ..
    also have "\<dots> = of_real (\<Sum>j\<in>UNIV. ?e j * tau ?D t + (if j = k then ?e j * (1 - tau ?D t) else 0))"
      unfolding h of_real_sum by (intro sum.cong refl) (simp add: distrib_left)
    also have "(\<Sum>j\<in>UNIV. ?e j * tau ?D t + (if j = k then ?e j * (1 - tau ?D t) else 0)) = ?e k * (1 - tau ?D t)"
      unfolding sum.distrib sum_distrib_right[symmetric] tr by simp
    finally have "complex_of_real ((cmod l)\<^sup>2 * (B \<bullet> ?X k)) = of_real (?e k * (1 - tau ?D t))"
      unfolding of_real_mult[of "(cmod l)\<^sup>2"] complex_norm_square rk by (simp add: mult_ac)
    thus ?thesis unfolding of_real_eq_iff t' by (simp add: mult.commute)
  qed
  show l0: "l \<noteq> 0"
  proof
    assume "l = 0"
    hence "?e k = 0" for k using er[of k] b(1) D2 by simp
    hence "B = 0" using hermitian_expansion[OF N b(1) t0 B(1)] by simp
    thus False using B(3) by simp
  qed
  show "cinner (y k) (B *v y k) = of_real (t * (cmod l)\<^sup>2) * r k" for k
  proof -
    have "?e k = (?D + t) / (?D * t) * (B \<bullet> outer (y k) (y k))" unfolding dual_coeff_def hs_outer_self[OF B(1)] B(2) by simp
    hence "B \<bullet> outer (y k) (y k) = t * (?D / (?D + t) * ?e k)" using b(1) t0 D2 by (simp add: field_simps)
    thus ?thesis unfolding er[symmetric] hs_outer_self[OF B(1)] rk by simp
  qed
  have xe: "B \<bullet> ?X k = ?D / (?D + t) / (cmod l)\<^sup>2 * ?e k" for k
  proof -
    have "B \<bullet> ?X k = (cmod l)\<^sup>2 * (B \<bullet> ?X k) / (cmod l)\<^sup>2" using l0 by simp
    thus ?thesis unfolding er by simp
  qed
  show "(\<Sum>k\<in>UNIV. r k) = 0" unfolding rk xe of_real_sum[symmetric] sum_distrib_left[symmetric] tr by simp
  show "(\<Sum>k\<in>UNIV. cinner (x k) (A *v x k) * r k) = of_real (?D / (?D + t) / (cmod l)\<^sup>2) * hs A B" if A: "adj A = A"
  proof -
    have "B \<bullet> A = (\<Sum>k\<in>UNIV. ?e k * (?X k \<bullet> A))" by (rule inner_expansion[OF N b(1) t0 B(1)])
    hence "(\<Sum>k\<in>UNIV. (A \<bullet> ?X k) * (B \<bullet> ?X k)) = ?D / (?D + t) / (cmod l)\<^sup>2 * (A \<bullet> B)"
      unfolding xe by (simp add: sum_distrib_left sum_divide_distrib inner_commute mult_ac)
    thus ?thesis unfolding hs_outer_self[OF A] rk hs_hermitian[OF A B(1)] of_real_mult[symmetric] of_real_sum[symmetric] by simp
  qed
qed

end
