theory Equiangular_Frame
  imports Plane_Families
begin

section \<open>The equiangular tight frame of a decomposition\<close>

text \<open>For a normal decomposition the $d^2$ vectors
$\lambda_k=\frac1{\sqrt2}(x_k\otimes y_k-y_k\otimes x_k)$ form an equiangular tight frame of the
antisymmetric subspace of $\mathbb C^d\otimes\mathbb C^d$.\<close>

lemma parameter_bounds:
  fixes t d :: real
  assumes t1: "t < 1" and tl: "- 1 \<le> t * d" and d: "2 \<le> d"
  shows "d + t > 0" and "t\<^sup>2 \<noteq> 1" and "- 1 < t"
proof -
  show tm: "- 1 < t"
  proof (rule ccontr)
    assume "\<not> - 1 < t"
    hence "t * d \<le> (- 1) * d" using d by (intro mult_right_mono) auto
    thus False using tl d by linarith
  qed
  show "d + t > 0" using tm d by linarith
  show "t\<^sup>2 \<noteq> 1" using tm t1 by (auto simp: power2_eq_1_iff)
qed

definition antisymmetric_vector :: "complex ^ 'd \<Rightarrow> complex ^ 'd \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex" where
  "antisymmetric_vector x y p = (x $ fst p * y $ snd p - y $ fst p * x $ snd p) / of_real (sqrt 2)"

lemma antisymmetric_vector_inner:
  "(\<Sum>p\<in>UNIV. cnj (antisymmetric_vector x y p) * antisymmetric_vector u v p)
     = cinner x u * cinner y v - cinner x v * cinner y u"
proof -
  have s: "complex_of_real (sqrt 2) * of_real (sqrt 2) = 2" by (simp add: of_real_mult[symmetric] del: of_real_mult)
  have "cnj (antisymmetric_vector x y p) * antisymmetric_vector u v p
      = (cnj (x $ fst p) * u $ fst p * (cnj (y $ snd p) * v $ snd p) - cnj (x $ fst p) * v $ fst p * (cnj (y $ snd p) * u $ snd p)
       - cnj (y $ fst p) * u $ fst p * (cnj (x $ snd p) * v $ snd p) + cnj (y $ fst p) * v $ fst p * (cnj (x $ snd p) * u $ snd p)) / 2" for p
  proof -
    have "cnj (antisymmetric_vector x y p) * antisymmetric_vector u v p
        = (cnj (x $ fst p) * cnj (y $ snd p) - cnj (y $ fst p) * cnj (x $ snd p)) * (u $ fst p * v $ snd p - v $ fst p * u $ snd p) / (of_real (sqrt 2) * of_real (sqrt 2))"
      by (simp add: antisymmetric_vector_def)
    thus ?thesis unfolding s by (simp add: algebra_simps)
  qed
  note e = this
  have c: "cinner a b * cinner a' b' = (\<Sum>p\<in>UNIV. cnj (a $ fst p) * b $ fst p * (cnj (a' $ snd p) * b' $ snd p))" for a b a' b' :: "complex ^ 'a"
    unfolding cinner_def sum_product sum_pair by simp
  have "(\<Sum>p\<in>UNIV. cnj (antisymmetric_vector x y p) * antisymmetric_vector u v p)
      = (cinner x u * cinner y v - cinner x v * cinner y u - cinner y u * cinner x v + cinner y v * cinner x u) / 2"
    unfolding e c sum.distrib[symmetric] sum_subtractf[symmetric] sum_divide_distrib ..
  also have "\<dots> = cinner x u * cinner y v - cinner x v * cinner y u" by (simp add: mult.commute[of "cinner y u"] mult.commute[of "cinner y v"])
  finally show ?thesis .
qed

lemma normal_tensor_sum:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and dt: "real CARD('d) + t > 0"
  shows "(\<Sum>m\<in>UNIV. x m $ a * cnj (x m $ c) * (y m $ b * cnj (y m $ e)))
     = of_real (real CARD('d) / (real CARD('d) + t)) * ((if a = c \<and> b = e then 1 else 0) + of_real t * (if a = e \<and> b = c then 1 else 0))"
proof -
  let ?D = "real CARD('d)"
  have k: "complex_of_real (?D + t) * of_real (?D / (?D + t)) = of_real ?D" unfolding of_real_mult[symmetric] using dt by simp
  have "of_real (?D + t) * (\<Sum>m\<in>UNIV. x m $ a * cnj (x m $ c) * (y m $ b * cnj (y m $ e)))
      = of_real (?D + t) * (of_real (?D / (?D + t)) * ((if a = c \<and> b = e then 1 else 0) + of_real t * (if a = e \<and> b = c then 1 else 0)))"
    unfolding mult.assoc[symmetric, of "of_real (?D + t)" "of_real (?D / (?D + t))"] k by (rule normal_decompositionD(5)[OF N])
  thus ?thesis by (rule mult_left_cancel[THEN iffD1, rotated]) (use dt in \<open>simp only: of_real_eq_0_iff\<close>)
qed

theorem equiangular_tight_frame:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
  defines "D \<equiv> real CARD('d)" and "lam \<equiv> \<lambda>k. antisymmetric_vector (x k) (y k)"
  shows "(\<Sum>p\<in>UNIV. cnj (lam k p) * lam k p) = of_real ((D - 1) * (1 - t) / (D + t))"
    and "j \<noteq> k \<Longrightarrow> cmod (\<Sum>p\<in>UNIV. cnj (lam j p) * lam k p) = (1 - t) / (D + t)"
    and "(\<Sum>k\<in>UNIV. lam k (a, b) * cnj (lam k (c, e)))
        = of_real (D * (1 - t) / (D + t)) * ((if a = c \<and> b = e then 1 else 0) - (if a = e \<and> b = c then 1 else 0))"
    and "j \<noteq> k \<Longrightarrow> \<exists>r > 0. (cinner (x j) (x k))\<^sup>2 = of_real r * (cinner (x j) (y k) * cinner (y j) (x k))"
    and "j \<noteq> k \<Longrightarrow> \<exists>r > 0. (cinner (y j) (y k))\<^sup>2 = of_real r * (cinner (x j) (y k) * cinner (y j) (x k))"
proof -
  have D2: "2 \<le> D" using d by (simp add: D_def)
  note b = parameter_bounds[OF t1 tl[folded D_def] D2]
  note R = normal_relations[OF N t0 b(2) b(1)[unfolded D_def], folded D_def]
  note ND = normal_decompositionD[OF N, folded D_def]
  have nu2: "(nu D t)\<^sup>2 = (1 + t * D) / (D + t)" unfolding nu_def using b(1) tl by (simp add: D_def)
  show "(\<Sum>p\<in>UNIV. cnj (lam k p) * lam k p) = of_real ((D - 1) * (1 - t) / (D + t))"
  proof -
    have "(\<Sum>p\<in>UNIV. cnj (lam k p) * lam k p) = of_real (1 - (nu D t)\<^sup>2)"
      unfolding lam_def antisymmetric_vector_inner ND(1-3) cinner_commute[of "x k" "y k"] by (simp add: power2_eq_square)
    also have "1 - (nu D t)\<^sup>2 = (D - 1) * (1 - t) / (D + t)" unfolding nu2 using b(1) by (simp add: field_simps)
    finally show ?thesis .
  qed
  show "cmod (\<Sum>p\<in>UNIV. cnj (lam j p) * lam k p) = (1 - t) / (D + t)" if jk: "j \<noteq> k"
  proof -
    have l: "(\<Sum>p\<in>UNIV. cnj (lam j p) * lam k p) = of_real (t - 1) * (cinner (x j) (y k) * cinner (y j) (x k))"
      unfolding lam_def antisymmetric_vector_inner R(1)[OF jk] by (simp add: algebra_simps)
    have "(cmod (cinner (x j) (y k)) * cmod (cinner (y j) (x k)))\<^sup>2 = (1 / (D + t))\<^sup>2"
      unfolding power_mult_distrib R(2,3)[OF jk] by (simp add: power2_eq_square)
    hence m: "cmod (cinner (x j) (y k)) * cmod (cinner (y j) (x k)) = 1 / (D + t)" using b(1) by (simp add: power2_eq_iff_nonneg)
    show ?thesis unfolding l norm_mult norm_of_real m using t1 by simp
  qed
  show "(\<Sum>k\<in>UNIV. lam k (a, b) * cnj (lam k (c, e)))
        = of_real (D * (1 - t) / (D + t)) * ((if a = c \<and> b = e then 1 else 0) - (if a = e \<and> b = c then 1 else 0))"
  proof -
    have s: "complex_of_real (sqrt 2) * of_real (sqrt 2) = 2" by (simp add: of_real_mult[symmetric] del: of_real_mult)
    note T = normal_tensor_sum[OF N b(1)[unfolded D_def], folded D_def]
    have "lam k (a, b) * cnj (lam k (c, e)) = (x k $ a * y k $ b - y k $ a * x k $ b) * (cnj (x k $ c) * cnj (y k $ e) - cnj (y k $ c) * cnj (x k $ e)) / (of_real (sqrt 2) * of_real (sqrt 2))" for k
      by (simp add: lam_def antisymmetric_vector_def)
    hence l: "lam k (a, b) * cnj (lam k (c, e)) = (x k $ a * cnj (x k $ c) * (y k $ b * cnj (y k $ e)) - x k $ a * cnj (x k $ e) * (y k $ b * cnj (y k $ c))
         - x k $ b * cnj (x k $ c) * (y k $ a * cnj (y k $ e)) + x k $ b * cnj (x k $ e) * (y k $ a * cnj (y k $ c))) / 2" for k
      unfolding s by (simp add: algebra_simps)
    have "(\<Sum>k\<in>UNIV. lam k (a, b) * cnj (lam k (c, e))) = ((\<Sum>m\<in>UNIV. x m $ a * cnj (x m $ c) * (y m $ b * cnj (y m $ e))) - (\<Sum>m\<in>UNIV. x m $ a * cnj (x m $ e) * (y m $ b * cnj (y m $ c)))
         - (\<Sum>m\<in>UNIV. x m $ b * cnj (x m $ c) * (y m $ a * cnj (y m $ e))) + (\<Sum>m\<in>UNIV. x m $ b * cnj (x m $ e) * (y m $ a * cnj (y m $ c)))) / 2"
      unfolding l sum.distrib[symmetric] sum_subtractf[symmetric] sum_divide_distrib ..
    also have "\<dots> = of_real (D / (D + t)) * (1 - of_real t) * ((if a = c \<and> b = e then 1 else 0) - (if a = e \<and> b = c then 1 else 0))"
    proof -
      define K where "K = complex_of_real (D / (D + t))"
      show ?thesis unfolding T K_def[symmetric] by (cases "a = c"; cases "b = e"; cases "a = e"; cases "b = c") (simp_all add: algebra_simps add_divide_distrib diff_divide_distrib)
    qed
    finally show ?thesis by simp
  qed
  have sq: "\<exists>r > 0. u\<^sup>2 = of_real r * c" if 1: "u * cnj v = of_real (tau D t)" and 2: "u * v = of_real t * c" for u v c
  proof -
    have "t\<^sup>2 / (D + t) > 0" using t0 b(1) by simp
    hence tt: "t * tau D t > 0" by (simp add: tau_def power2_eq_square)
    have v0: "v \<noteq> 0" using 1 tt by auto
    have "u\<^sup>2 * of_real ((cmod v)\<^sup>2) = (u * v) * (u * cnj v)" unfolding complex_norm_square by (simp add: power2_eq_square)
    also have "\<dots> = of_real (t * tau D t) * c" unfolding 1 2 by simp
    finally have "u\<^sup>2 = of_real (t * tau D t / (cmod v)\<^sup>2) * c" using v0 by (simp add: field_simps)
    moreover have "t * tau D t / (cmod v)\<^sup>2 > 0" using tt v0 by simp
    ultimately show ?thesis by blast
  qed
  show "\<exists>r > 0. (cinner (x j) (x k))\<^sup>2 = of_real r * (cinner (x j) (y k) * cinner (y j) (x k))" if jk: "j \<noteq> k"
    by (rule sq[OF _ R(1)[OF jk]]) (use ND(4)[OF jk] in \<open>simp add: cinner_commute[of "y k" "y j"]\<close>)
  show "\<exists>r > 0. (cinner (y j) (y k))\<^sup>2 = of_real r * (cinner (x j) (y k) * cinner (y j) (x k))" if jk: "j \<noteq> k"
  proof (rule sq)
    have "cnj (cinner (x j) (x k) * cinner (y k) (y j)) = of_real (tau D t)" unfolding ND(4)[OF jk] by simp
    thus "cinner (y j) (y k) * cnj (cinner (x j) (x k)) = of_real (tau D t)" by (simp add: cinner_commute[of "y k" "y j"] mult.commute)
    show "cinner (y j) (y k) * cinner (x j) (x k) = of_real t * (cinner (x j) (y k) * cinner (y j) (x k))" using R(1)[OF jk] by (simp only: mult.commute)
  qed
qed

end
