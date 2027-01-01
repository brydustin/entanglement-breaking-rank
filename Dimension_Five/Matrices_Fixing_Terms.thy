theory Matrices_Fixing_Terms
  imports Commuting_Up_To_Phase
begin

section \<open>Matrices determined by their action on the terms\<close>

lemma sum_indicator:
  fixes f :: "'d::finite \<Rightarrow> complex"
  shows "(\<Sum>a\<in>UNIV. f a * (if a = k then 1 else 0)) = f k" and "(\<Sum>a\<in>UNIV. f a * (if k = a then 1 else 0)) = f k"
  by (simp_all add: if_distrib cong: if_cong)

lemma tensor_contraction:
  fixes W :: "complex ^ 'd::finite ^ 'd"
  shows "(\<Sum>a\<in>UNIV. W $ i $ a * ((if a = k \<and> b = e then 1 else 0) + t * (if a = e \<and> b = k then 1 else 0))) = (if b = e then W $ i $ k else 0) + t * (if b = k then W $ i $ e else 0)"
    and "(\<Sum>c\<in>UNIV. W $ c $ k * ((if i = c \<and> b = e then 1 else 0) + t * (if i = e \<and> b = c then 1 else 0))) = (if b = e then W $ i $ k else 0) + t * (if i = e then W $ b $ k else 0)"
proof -
  have p: "u * (p + t * q) = u * p + t * (u * q)" for u p q :: complex by (simp add: algebra_simps)
  show "(\<Sum>a\<in>UNIV. W $ i $ a * ((if a = k \<and> b = e then 1 else 0) + t * (if a = e \<and> b = k then 1 else 0))) = (if b = e then W $ i $ k else 0) + t * (if b = k then W $ i $ e else 0)"
    unfolding p sum.distrib sum_distrib_left[symmetric]
    by (cases "b = e"; cases "b = k") (simp_all only: simp_thms if_True if_False sum_indicator mult_zero_right sum.neutral_const)
  show "(\<Sum>c\<in>UNIV. W $ c $ k * ((if i = c \<and> b = e then 1 else 0) + t * (if i = e \<and> b = c then 1 else 0))) = (if b = e then W $ i $ k else 0) + t * (if i = e then W $ b $ k else 0)"
    unfolding p sum.distrib sum_distrib_left[symmetric]
    by (cases "b = e"; cases "i = e") (simp_all only: simp_thms if_True if_False sum_indicator mult_zero_right sum.neutral_const)
qed

lemma cancel_factors: "d \<noteq> 0 \<Longrightarrow> t \<noteq> 0 \<Longrightarrow> d * (u + t * p) = d * (u + t * q) \<Longrightarrow> p = q" for d t u p q :: complex
  by simp

text \<open>A unitary matrix that fixes every term is a multiple of the identity.\<close>

lemma scalar_if_fixes_terms:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and W: "adj W ** W = mat 1" and f: "\<And>k. W *v x k = a k *s x k"
  shows "\<exists>s. W = mat s"
proof -
  let ?D = "complex_of_real (real CARD('d) + t)" and ?d = "complex_of_real (real CARD('d))"
  note n = normal_decompositionD[OF N]
  have a1: "cmod (a m) = 1" for m using unit_vector_phase[OF n(1)[of m], of "a m"] unitary_cinner[OF W, of "x m" "x m"] unfolding f n(1) by blast
  have r: "(\<Sum>c\<in>UNIV. W $ c $ k * cnj (x m $ c)) = a m * cnj (x m $ k)" for m k
  proof -
    have "cnj (a m) * cinner (x m) (W *v axis k 1) = cinner (x m) (axis k 1)" using unitary_cinner[OF W, of "x m" "axis k 1"] unfolding f cinner_scale_left .
    hence "a m * cnj (a m) * cinner (x m) (W *v axis k 1) = a m * cinner (x m) (axis k 1)" by (simp add: mult.assoc)
    moreover have "a m * cnj (a m) = 1" using complex_norm_square[of "a m"] a1[of m] by simp
    moreover have "cinner (x m) (axis k 1) = cnj (x m $ k)" using cinner_commute[of "x m" "axis k 1"] unfolding axis_entry(1) .
    moreover have "cinner (x m) (W *v axis k 1) = (\<Sum>c\<in>UNIV. W $ c $ k * cnj (x m $ c))" unfolding axis_entry(2) cinner_def by (simp add: mult.commute)
    ultimately show ?thesis by simp
  qed
  have l: "(\<Sum>c\<in>UNIV. W $ i $ c * x m $ c) = a m * x m $ i" for m i
    using arg_cong[OF f[of m], of "\<lambda>v. v $ i"] by (simp add: matrix_vector_mult_def)
  have e: "(if b = k then W $ i $ e else 0) = (if i = e then W $ b $ k else 0)" for i k b e
  proof -
    have "(\<Sum>c\<in>UNIV. W $ i $ c * (?D * (\<Sum>m\<in>UNIV. x m $ c * cnj (x m $ k) * (y m $ b * cnj (y m $ e)))))
        = ?D * (\<Sum>m\<in>UNIV. \<Sum>c\<in>UNIV. W $ i $ c * (x m $ c * cnj (x m $ k) * (y m $ b * cnj (y m $ e))))"
      by (simp only: sum_distrib_left mult.left_commute[of _ ?D]) (rule sum.swap)
    also have "\<dots> = ?D * (\<Sum>m\<in>UNIV. a m * x m $ i * cnj (x m $ k) * (y m $ b * cnj (y m $ e)))"
      unfolding l[symmetric] sum_distrib_right by (simp only: mult.assoc)
    also have "\<dots> = ?D * (\<Sum>m\<in>UNIV. x m $ i * (a m * cnj (x m $ k)) * (y m $ b * cnj (y m $ e)))" by (simp only: mult_ac)
    also have "\<dots> = ?D * (\<Sum>m\<in>UNIV. \<Sum>c\<in>UNIV. W $ c $ k * (x m $ i * cnj (x m $ c) * (y m $ b * cnj (y m $ e))))"
      unfolding r[symmetric] sum_distrib_left sum_distrib_right by (simp only: mult_ac)
    also have "\<dots> = (\<Sum>c\<in>UNIV. W $ c $ k * (?D * (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ c) * (y m $ b * cnj (y m $ e)))))"
      by (simp only: sum_distrib_left mult.left_commute[of _ ?D]) (rule sum.swap)
    finally have eq: "?d * ((if b = e then W $ i $ k else 0) + of_real t * (if b = k then W $ i $ e else 0)) = ?d * ((if b = e then W $ i $ k else 0) + of_real t * (if i = e then W $ b $ k else 0))"
      unfolding n(5) mult.left_commute[of _ ?d] sum_distrib_left[symmetric] tensor_contraction .
    show ?thesis by (rule cancel_factors[OF _ _ eq]) (use t0 in simp_all)
  qed
  fix k :: 'd
  have "W $ i $ j = mat (W $ k $ k) $ i $ j" for i j
    using e[where b = k and k = k and i = i and e = j] unfolding mat_def vec_lambda_beta by (simp only: if_True simp_thms)
  hence "W = mat (W $ k $ k)" unfolding vec_eq_iff by blast
  thus ?thesis ..
qed

text \<open>A matrix $W$ with constant $\langle x_k,Wx_k\rangle$ is a multiple of the identity.\<close>

lemma scalar_if_constant_overlaps:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and dt: "real CARD('d) + t > 0" and s: "\<And>k. cinner (x k) (W *v x k) = s"
  shows "W = mat s"
proof -
  let ?D = "complex_of_real (real CARD('d) + t)" and ?d = "complex_of_real (real CARD('d))"
  note n = normal_decompositionD[OF N]
  define B where "B = W - mat s"
  have B0: "(\<Sum>c\<in>UNIV. \<Sum>a\<in>UNIV. B $ c $ a * (x m $ a * cnj (x m $ c))) = 0" for m
  proof -
    have mv: "(mat s :: complex ^ 'd ^ 'd) *v v = s *s v" for v by (simp add: vec_eq_iff matrix_vector_mult_def mat_def if_distrib if_distribR cong: if_cong)
    have "cinner (x m) (B *v x m) = 0" unfolding B_def matrix_vector_mult_diff_rdistrib cinner_diff_right s mv cinner_scale_right n(1) by simp
    thus ?thesis unfolding cinner_def matrix_vector_mult_def vec_lambda_beta sum_distrib_left by (simp only: mult_ac)
  qed
  have e: "(if b = e then (\<Sum>c\<in>UNIV. B $ c $ c) else 0) + of_real t * B $ b $ e = 0" for b e
  proof -
    have "0 = ?D * (\<Sum>m\<in>UNIV. (\<Sum>c\<in>UNIV. \<Sum>a\<in>UNIV. B $ c $ a * (x m $ a * cnj (x m $ c))) * (y m $ b * cnj (y m $ e)))" unfolding B0 by simp
    also have "\<dots> = (\<Sum>m\<in>UNIV. \<Sum>c\<in>UNIV. \<Sum>a\<in>UNIV. B $ c $ a * (?D * (x m $ a * cnj (x m $ c) * (y m $ b * cnj (y m $ e)))))"
      by (simp only: sum_distrib_left sum_distrib_right mult_ac)
    also have "\<dots> = (\<Sum>c\<in>UNIV. \<Sum>a\<in>UNIV. \<Sum>m\<in>UNIV. B $ c $ a * (?D * (x m $ a * cnj (x m $ c) * (y m $ b * cnj (y m $ e)))))" by (rule sum_rotate)
    also have "\<dots> = (\<Sum>c\<in>UNIV. \<Sum>a\<in>UNIV. B $ c $ a * (?d * ((if a = c \<and> b = e then 1 else 0) + of_real t * (if a = e \<and> b = c then 1 else 0))))"
      unfolding sum_distrib_left[symmetric] n(5) ..
    also have "\<dots> = ?d * (\<Sum>c\<in>UNIV. (if b = e then B $ c $ c else 0) + of_real t * (if b = c then B $ c $ e else 0))"
      unfolding mult.left_commute[of _ ?d] sum_distrib_left[symmetric] tensor_contraction(1) ..
    also have "\<dots> = ?d * ((if b = e then (\<Sum>c\<in>UNIV. B $ c $ c) else 0) + of_real t * B $ b $ e)" by (simp add: sum.distrib flip: sum_distrib_left)
    finally show ?thesis by simp
  qed
  define T where "T = (\<Sum>c\<in>UNIV. B $ c $ c)"
  have "(\<Sum>b\<in>UNIV. T + of_real t * B $ b $ b) = 0" using e unfolding T_def[symmetric] by (intro sum.neutral) (metis (full_types))
  hence "?D * T = 0" unfolding sum.distrib sum_distrib_left[symmetric] T_def[symmetric] by (simp add: distrib_right)
  moreover have "?D \<noteq> 0" unfolding of_real_eq_0_iff using dt by simp
  ultimately have T0: "T = 0" by simp
  have "B $ b $ e = 0" for b e
  proof -
    have "of_real t * B $ b $ e = 0" using e[of b e] unfolding T_def[symmetric] T0 if_cancel add_0_left .
    thus ?thesis using t0 by (simp only: mult_eq_0_iff of_real_eq_0_iff simp_thms)
  qed
  hence "B = 0" by (simp add: vec_eq_iff)
  thus ?thesis unfolding B_def by simp
qed

end
