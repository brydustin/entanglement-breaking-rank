theory Small_Errors
  imports Weyl_Heisenberg_Limits
begin

section \<open>Errors that are small compared with $t$\<close>

text \<open>\<open>small t f\<close> says $f_n=o(t_n)$, and \<open>half_small t f\<close> says $|f_n|^2=o(t_n)$.\<close>

definition small :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> 'a::real_normed_vector) \<Rightarrow> bool" where
  "small t f \<longleftrightarrow> (\<lambda>n. norm (f n) / t n) \<longlonglongrightarrow> 0"

definition half_small :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> 'a::real_normed_vector) \<Rightarrow> bool" where
  "half_small t f \<longleftrightarrow> (\<lambda>n. (norm (f n))\<^sup>2 / t n) \<longlonglongrightarrow> 0"

lemma norm_scale_vector: "norm (c *s v) = cmod c * norm v" for v :: "complex ^ 'd::finite"
proof -
  have "(norm (c *s v))\<^sup>2 = (cmod c * norm v)\<^sup>2"
    unfolding norm_vec_def L2_set_def by (simp add: norm_mult power_mult_distrib sum_distrib_left[symmetric] sum_nonneg)
  thus ?thesis by (simp add: power2_eq_iff_nonneg)
qed

lemma norm_cinner_le: "cmod (cinner u v) \<le> norm u * norm v" for u v :: "complex ^ 'd::finite"
proof -
  have "(cmod (cinner u v))\<^sup>2 \<le> (norm u * norm v)\<^sup>2"
    using cauchy_schwarz[OF cinner_self_norm cinner_self_norm, of u v] by (simp add: power_mult_distrib)
  thus ?thesis by (rule power2_le_imp_le) simp
qed

lemma small_bound:
  assumes g: "(\<lambda>n. g n / t n) \<longlonglongrightarrow> 0" and le: "\<And>n. norm (f n) \<le> C * \<bar>g n\<bar>"
  shows "small t f"
proof -
  have "norm (norm (f n) / t n) \<le> C * \<bar>g n / t n\<bar>" for n
  proof -
    have "norm (f n) / \<bar>t n\<bar> \<le> C * \<bar>g n\<bar> / \<bar>t n\<bar>" by (rule divide_right_mono[OF le]) simp
    thus ?thesis unfolding real_norm_def abs_divide abs_norm_cancel times_divide_eq_right .
  qed
  hence "\<forall>\<^sub>F n in sequentially. norm (norm (f n) / t n) \<le> C * \<bar>g n / t n\<bar>" by (intro always_eventually allI)
  moreover have "(\<lambda>n. C * \<bar>g n / t n\<bar>) \<longlonglongrightarrow> 0" using tendsto_mult[OF tendsto_const[of C] tendsto_rabs[OF g]] by (simp only: abs_zero mult_zero_right)
  ultimately show ?thesis unfolding small_def by (rule Lim_null_comparison)
qed

lemma small_le: "small t g \<Longrightarrow> (\<And>n. norm (f n) \<le> C * norm (g n)) \<Longrightarrow> small t f"
  unfolding small_def[of t g] by (rule small_bound[where C = C and g = "\<lambda>n. norm (g n)"]) simp_all

lemma small_zero: "small t (\<lambda>_. 0)" by (simp add: small_def)

lemma small_add:
  assumes "small t f" "small t g" shows "small t (\<lambda>n. f n + g n)"
proof (rule small_bound[where C = 1])
  show "(\<lambda>n. (norm (f n) + norm (g n)) / t n) \<longlonglongrightarrow> 0"
    using tendsto_add[OF assms[unfolded small_def]] by (simp add: add_divide_distrib)
  show "norm (f n + g n) \<le> 1 * \<bar>norm (f n) + norm (g n)\<bar>" for n using norm_triangle_ineq[of "f n" "g n"] by simp
qed

lemma small_minus: "small t f \<Longrightarrow> small t (\<lambda>n. - f n)" by (simp add: small_def)

lemma small_diff: "small t f \<Longrightarrow> small t g \<Longrightarrow> small t (\<lambda>n. f n - g n)"
  using small_add[OF _ small_minus, of t f g] by simp

lemma small_sum: "(\<And>k. k \<in> K \<Longrightarrow> small t (f k)) \<Longrightarrow> small t (\<lambda>n. \<Sum>k\<in>K. f k n)"
  by (induction K rule: infinite_finite_induct) (simp_all add: small_zero small_add)

lemma convergent_bound: "g \<longlonglongrightarrow> b \<Longrightarrow> \<exists>C \<ge> 0. \<forall>n. norm (g n) \<le> C" for g :: "nat \<Rightarrow> 'a::real_normed_vector"
  using Bseq_def convergent_imp_Bseq[OF convergentI] by (metis less_imp_le)

lemma small_mult: "small t f \<Longrightarrow> g \<longlonglongrightarrow> b \<Longrightarrow> small t (\<lambda>n. f n * g n)" "small t f \<Longrightarrow> g \<longlonglongrightarrow> b \<Longrightarrow> small t (\<lambda>n. g n * f n)"
  for f g :: "nat \<Rightarrow> complex"
proof -
  assume f: "small t f" and g: "g \<longlonglongrightarrow> b"
  obtain C where C: "\<And>n. cmod (g n) \<le> C" using convergent_bound[OF g] by blast
  have "norm (f n * g n) \<le> C * norm (f n)" for n using mult_right_mono[OF C[of n] norm_ge_zero[of "f n"]] by (simp add: norm_mult mult.commute)
  thus "small t (\<lambda>n. f n * g n)" by (rule small_le[OF f])
  thus "small t (\<lambda>n. g n * f n)" by (simp add: mult.commute)
qed

lemma small_scale:
  fixes v :: "nat \<Rightarrow> complex ^ 'd::finite"
  shows "small t f \<Longrightarrow> v \<longlonglongrightarrow> b \<Longrightarrow> small t (\<lambda>n. f n *s v n)" "small t v \<Longrightarrow> g \<longlonglongrightarrow> c \<Longrightarrow> small t (\<lambda>n. g n *s v n)"
proof -
  assume f: "small t f" and v: "v \<longlonglongrightarrow> b"
  obtain C where C: "\<And>n. norm (v n) \<le> C" using convergent_bound[OF v] by blast
  have "norm (f n *s v n) \<le> C * norm (f n)" for n using mult_right_mono[OF C[of n] norm_ge_zero[of "f n"]] by (simp add: norm_scale_vector mult.commute)
  thus "small t (\<lambda>n. f n *s v n)" by (rule small_le[OF f])
next
  assume v: "small t v" and g: "g \<longlonglongrightarrow> c"
  obtain C where C: "\<And>n. cmod (g n) \<le> C" using convergent_bound[OF g] by blast
  have "norm (g n *s v n) \<le> C * norm (v n)" for n using mult_right_mono[OF C[of n] norm_ge_zero[of "v n"]] by (simp add: norm_scale_vector)
  thus "small t (\<lambda>n. g n *s v n)" by (rule small_le[OF v])
qed

lemma small_cinner:
  fixes v w :: "nat \<Rightarrow> complex ^ 'd::finite"
  assumes v: "small t v" and w: "w \<longlonglongrightarrow> b" shows "small t (\<lambda>n. cinner (v n) (w n))" "small t (\<lambda>n. cinner (w n) (v n))"
proof -
  obtain C where C: "\<And>n. norm (w n) \<le> C" using convergent_bound[OF w] by blast
  have "norm (cinner (v n) (w n)) \<le> C * norm (v n)" for n
    using norm_cinner_le[of "v n" "w n"] mult_left_mono[OF C[of n] norm_ge_zero[of "v n"]] by (simp add: mult.commute)
  thus "small t (\<lambda>n. cinner (v n) (w n))" by (rule small_le[OF v])
  thus "small t (\<lambda>n. cinner (w n) (v n))" unfolding small_def cmod_cinner_commute[of "w _"] .
qed

lemma small_cnj: "small t f \<Longrightarrow> small t (\<lambda>n. cnj (f n))" by (simp add: small_def)

lemma small_t_times:
  fixes f :: "nat \<Rightarrow> complex"
  assumes "f \<longlonglongrightarrow> 0" shows "small t (\<lambda>n. of_real (t n) * f n)"
proof -
  have le: "norm (norm (of_real (t n) * f n) / t n) \<le> cmod (f n)" for n by (cases "t n = 0") (simp_all only: norm_mult norm_divide norm_of_real real_norm_def abs_mult abs_norm_cancel, simp_all)
  show ?thesis unfolding small_def by (rule Lim_null_comparison[OF always_eventually[OF allI[OF le]] tendsto_norm_zero[OF assms]])
qed

lemma small_t_scale:
  fixes v :: "nat \<Rightarrow> complex ^ 'd::finite"
  assumes "v \<longlonglongrightarrow> 0" shows "small t (\<lambda>n. of_real (t n) *s v n)"
proof -
  have le: "norm (norm (complex_of_real (t n) *s v n) / t n) \<le> norm (v n)" for n by (cases "t n = 0") (simp_all only: norm_scale_vector norm_divide norm_of_real real_norm_def abs_mult abs_norm_cancel, simp_all)
  show ?thesis unfolding small_def by (rule Lim_null_comparison[OF always_eventually[OF allI[OF le]] tendsto_norm_zero[OF assms]])
qed

lemma small_quotient: "small t f \<Longrightarrow> (\<lambda>n. f n / of_real (t n)) \<longlonglongrightarrow> 0" for f :: "nat \<Rightarrow> complex"
proof (rule tendsto_norm_zero_cancel)
  assume "small t f"
  from tendsto_rabs_zero[OF this[unfolded small_def]] show "(\<lambda>n. norm (f n / of_real (t n))) \<longlonglongrightarrow> 0" by (simp only: norm_divide norm_of_real abs_divide abs_norm_cancel)
qed

lemma small_quotient_vector: "small t v \<Longrightarrow> (\<lambda>n. of_real (1 / t n) *s v n) \<longlonglongrightarrow> 0" for v :: "nat \<Rightarrow> complex ^ 'd::finite"
proof (rule tendsto_norm_zero_cancel)
  assume "small t v"
  from tendsto_rabs_zero[OF this[unfolded small_def]] show "(\<lambda>n. norm (complex_of_real (1 / t n) *s v n)) \<longlonglongrightarrow> 0"
    by (simp only: norm_scale_vector norm_of_real abs_divide abs_norm_cancel abs_one times_divide_eq_left mult_1_left)
qed

lemma small_half_product:
  assumes f: "half_small t f" and g: "half_small t g" and le: "\<And>n. norm (h n) \<le> norm (f n) * norm (g n)"
  shows "small t h"
proof (rule small_bound[where C = 1])
  show "(\<lambda>n. ((norm (f n))\<^sup>2 + (norm (g n))\<^sup>2) / t n) \<longlonglongrightarrow> 0"
    using tendsto_add[OF f[unfolded half_small_def] g[unfolded half_small_def]] by (simp add: add_divide_distrib)
  fix n
  have "0 \<le> (norm (f n) - norm (g n))\<^sup>2" "0 \<le> norm (f n) * norm (g n)" by simp_all
  hence "norm (f n) * norm (g n) \<le> (norm (f n))\<^sup>2 + (norm (g n))\<^sup>2" unfolding power2_diff by linarith
  thus "norm (h n) \<le> 1 * \<bar>(norm (f n))\<^sup>2 + (norm (g n))\<^sup>2\<bar>" using le[of n] by simp
qed

lemma half_mult: "half_small t f \<Longrightarrow> half_small t g \<Longrightarrow> small t (\<lambda>n. f n * g n)" for f g :: "nat \<Rightarrow> complex"
  by (rule small_half_product[of t f g]) (simp_all add: norm_mult)

lemma half_scale: "half_small t f \<Longrightarrow> half_small t v \<Longrightarrow> small t (\<lambda>n. f n *s v n)" for v :: "nat \<Rightarrow> complex ^ 'd::finite"
  by (rule small_half_product[of t f v]) (simp_all add: norm_scale_vector)

lemma half_iff: "half_small t f \<longleftrightarrow> small t (\<lambda>n. (norm (f n))\<^sup>2)"
  by (simp add: half_small_def small_def)

lemma half_le:
  assumes g: "half_small t g" and le: "\<And>n. norm (f n) \<le> C * norm (g n)"
  shows "half_small t f"
  unfolding half_iff
proof (rule small_bound[OF g[unfolded half_small_def]])
  show "norm ((norm (f n))\<^sup>2) \<le> C\<^sup>2 * \<bar>(norm (g n))\<^sup>2\<bar>" for n using power_mono[OF le[of n] norm_ge_zero, of 2] by (simp add: power_mult_distrib)
qed

lemma half_add:
  assumes "half_small t f" "half_small t g" shows "half_small t (\<lambda>n. f n + g n)"
  unfolding half_iff
proof (rule small_bound[where C = 2])
  show "(\<lambda>n. ((norm (f n))\<^sup>2 + (norm (g n))\<^sup>2) / t n) \<longlonglongrightarrow> 0"
    using tendsto_add[OF assms[unfolded half_small_def]] by (simp add: add_divide_distrib)
  fix n
  have "(norm (f n + g n))\<^sup>2 \<le> (norm (f n) + norm (g n))\<^sup>2" by (intro power_mono norm_triangle_ineq) simp
  moreover have "0 \<le> (norm (f n) - norm (g n))\<^sup>2" by simp
  ultimately show "norm ((norm (f n + g n))\<^sup>2) \<le> 2 * \<bar>(norm (f n))\<^sup>2 + (norm (g n))\<^sup>2\<bar>" unfolding power2_sum power2_diff by simp
qed

lemma half_minus: "half_small t f \<Longrightarrow> half_small t (\<lambda>n. - f n)" by (simp add: half_small_def)

lemma half_diff: "half_small t f \<Longrightarrow> half_small t g \<Longrightarrow> half_small t (\<lambda>n. f n - g n)"
  using half_add[OF _ half_minus, of t f g] by simp

lemma half_zero: "half_small t (\<lambda>_. 0)" by (simp add: half_small_def)

lemma half_sum: "(\<And>k. k \<in> K \<Longrightarrow> half_small t (f k)) \<Longrightarrow> half_small t (\<lambda>n. \<Sum>k\<in>K. f k n)"
  by (induction K rule: infinite_finite_induct) (simp_all add: half_zero half_add)

lemma half_bounded_mult: "half_small t f \<Longrightarrow> g \<longlonglongrightarrow> b \<Longrightarrow> half_small t (\<lambda>n. g n * f n)" for f g :: "nat \<Rightarrow> complex"
proof -
  assume f: "half_small t f" and g: "g \<longlonglongrightarrow> b"
  obtain C where C: "\<And>n. cmod (g n) \<le> C" using convergent_bound[OF g] by blast
  show ?thesis by (rule half_le[OF f, of _ C]) (simp add: norm_mult mult_right_mono C)
qed

lemma half_bounded_scale:
  fixes v :: "nat \<Rightarrow> complex ^ 'd::finite"
  shows "half_small t f \<Longrightarrow> v \<longlonglongrightarrow> b \<Longrightarrow> half_small t (\<lambda>n. f n *s v n)" "half_small t v \<Longrightarrow> g \<longlonglongrightarrow> c \<Longrightarrow> half_small t (\<lambda>n. g n *s v n)"
proof -
  assume f: "half_small t f" and v: "v \<longlonglongrightarrow> b"
  obtain C where C: "\<And>n. norm (v n) \<le> C" using convergent_bound[OF v] by blast
  have "norm (f n *s v n) \<le> C * norm (f n)" for n using mult_right_mono[OF C[of n] norm_ge_zero[of "f n"]] by (simp add: norm_scale_vector mult.commute)
  thus "half_small t (\<lambda>n. f n *s v n)" by (rule half_le[OF f])
next
  assume v: "half_small t v" and g: "g \<longlonglongrightarrow> c"
  obtain C where C: "\<And>n. cmod (g n) \<le> C" using convergent_bound[OF g] by blast
  show "half_small t (\<lambda>n. g n *s v n)" by (rule half_le[OF v, of _ C]) (simp add: norm_scale_vector mult_right_mono C)
qed

lemma half_cinner:
  fixes v w :: "nat \<Rightarrow> complex ^ 'd::finite"
  assumes v: "half_small t v" and w: "w \<longlonglongrightarrow> b" shows "half_small t (\<lambda>n. cinner (w n) (v n))"
proof -
  obtain C where C: "\<And>n. norm (w n) \<le> C" using convergent_bound[OF w] by blast
  have "norm (cinner (w n) (v n)) \<le> C * norm (v n)" for n
    using norm_cinner_le[of "w n" "v n"] mult_right_mono[OF C[of n] norm_ge_zero[of "v n"]] by linarith
  thus ?thesis by (rule half_le[OF v])
qed

lemma half_t_scale:
  fixes v :: "nat \<Rightarrow> complex ^ 'd::finite"
  assumes t: "t \<longlonglongrightarrow> 0" and v: "v \<longlonglongrightarrow> b"
  shows "half_small t (\<lambda>n. of_real (t n) *s v n)"
proof -
  have "(norm (complex_of_real (t n) *s v n))\<^sup>2 / t n = t n * (norm (v n))\<^sup>2" for n
  proof -
    have "(norm (complex_of_real (t n) *s v n))\<^sup>2 = (t n)\<^sup>2 * (norm (v n))\<^sup>2"
      unfolding norm_scale_vector power_mult_distrib norm_of_real power2_abs ..
    thus ?thesis by (simp add: power2_eq_square)
  qed
  moreover have "(\<lambda>n. t n * (norm (v n))\<^sup>2) \<longlonglongrightarrow> 0 * (norm b)\<^sup>2" by (intro tendsto_intros t v)
  ultimately show ?thesis by (simp add: half_small_def)
qed

lemma small_tendsto_zero:
  assumes f: "small t f" and t: "t \<longlonglongrightarrow> 0" "\<And>n. t n \<noteq> 0" shows "f \<longlonglongrightarrow> 0"
proof (rule tendsto_norm_zero_cancel)
  have "(\<lambda>n. norm (f n) / t n * t n) \<longlonglongrightarrow> 0 * 0" by (intro tendsto_mult t(1) f[unfolded small_def])
  thus "(\<lambda>n. norm (f n)) \<longlonglongrightarrow> 0" using t(2) by simp
qed

end
