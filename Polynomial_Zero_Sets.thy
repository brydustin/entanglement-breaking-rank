theory Polynomial_Zero_Sets
  imports Complex_Matrix_Spaces
begin

section \<open>The zero set of a polynomial is negligible\<close>

lemma polynomial_line_zeros:
  fixes g :: "'a::euclidean_space \<Rightarrow> real"
  assumes g: "real_polynomial_function g" and g0: "g 0 \<noteq> 0"
  shows "finite {c. g (c *\<^sub>R x) = 0}"
proof -
  have "bounded_linear (\<lambda>c. c *\<^sub>R x)" by (rule bounded_linear_scaleR_left)
  hence "polynomial_function (\<lambda>c :: real. c *\<^sub>R x)" by (rule polynomial_function_bounded_linear)
  hence "real_polynomial_function (g \<circ> (\<lambda>c. c *\<^sub>R x))" using g by (rule real_polynomial_function_compose)
  then obtain a n where a: "g \<circ> (\<lambda>c. c *\<^sub>R x) = (\<lambda>c. \<Sum>i\<le>n. a i * c ^ i)" unfolding real_polynomial_function_iff_sum by blast
  have e: "g (c *\<^sub>R x) = (\<Sum>i\<le>n. a i * c ^ i)" for c using fun_cong[OF a, of c] by simp
  have "(\<Sum>i\<le>n. a i * 0 ^ i) \<noteq> 0" using g0 e[of 0] by simp
  hence "a 0 \<noteq> 0" by (simp add: power_0_left if_distrib cong: if_cong)
  thus ?thesis unfolding e by (subst polyfun_finite_roots) blast
qed

theorem negligible_polynomial_zeros:
  fixes f :: "'a::euclidean_space \<Rightarrow> real"
  assumes f: "real_polynomial_function f" and a: "f a \<noteq> 0"
  shows "negligible {x. f x = 0}"
proof -
  define g where "g x = f (a + x)" for x
  have "polynomial_function (\<lambda>x. a + x)" by (intro polynomial_function_add polynomial_function_const polynomial_function_id)
  hence "real_polynomial_function (f \<circ> (\<lambda>x. a + x))" using f by (rule real_polynomial_function_compose)
  hence g: "real_polynomial_function g" unfolding g_def o_def .
  have g0: "g 0 \<noteq> 0" using a by (simp add: g_def)
  have "continuous_on UNIV g" by (intro continuous_at_imp_continuous_on ballI continuous_real_polymonial_function g)
  hence mg [measurable]: "g \<in> borel_measurable borel" by (rule borel_measurable_continuous_onI)
  have "AE x in lborel. AE c in lborel. g (c *\<^sub>R x) \<noteq> 0" for x
  proof (rule AE_I2)
    fix x
    have "{c. g (c *\<^sub>R x) = 0} \<in> null_sets lborel" using polynomial_line_zeros[OF g g0] by (rule finite_imp_null_set_lborel)
    thus "AE c in lborel. g (c *\<^sub>R x) \<noteq> 0" by (rule AE_I') auto
  qed
  hence "AE c in lborel. AE x in lborel. g (c *\<^sub>R x) \<noteq> 0"
  proof (subst lborel_pair.AE_commute)
    have "(\<lambda>p :: real \<times> 'a. g (fst p *\<^sub>R snd p)) \<in> borel_measurable (borel \<Otimes>\<^sub>M borel)" by measurable
    hence "{p \<in> space (borel \<Otimes>\<^sub>M borel :: (real \<times> 'a) measure). g (fst p *\<^sub>R snd p) \<noteq> 0} \<in> sets (borel \<Otimes>\<^sub>M borel)" by measurable
    thus "{p \<in> space (lborel \<Otimes>\<^sub>M lborel :: (real \<times> 'a) measure). g (fst p *\<^sub>R snd p) \<noteq> 0} \<in> sets (lborel \<Otimes>\<^sub>M lborel)"
      by (simp add: space_pair_measure cong: sets_pair_measure_cong)
  qed
  moreover have "AE c :: real in lborel. c \<noteq> 0" by (rule AE_lborel_singleton)
  ultimately have "AE c :: real in lborel. c \<noteq> 0 \<and> (AE x in lborel. g (c *\<^sub>R x) \<noteq> 0)" by eventually_elim simp
  moreover have "ae_filter (lborel :: real measure) \<noteq> bot" unfolding ae_filter_eq_bot_iff by simp
  ultimately obtain c :: real where c: "c \<noteq> 0" "AE x in lborel. g (c *\<^sub>R x) \<noteq> 0" using eventually_happens' by blast
  have "{x \<in> space lborel. \<not> g (c *\<^sub>R x) \<noteq> 0} \<in> null_sets lborel" using c(2) by (subst (asm) AE_iff_null) simp_all
  hence "negligible {x. g (c *\<^sub>R x) = 0}" unfolding negligible_iff_null_sets by (simp add: null_sets_completionI)
  hence "negligible ((\<lambda>x. c *\<^sub>R x) ` {x. g (c *\<^sub>R x) = 0})" by (rule negligible_linear_image[OF bounded_linear.linear[OF bounded_linear_scaleR_right]])
  moreover have "(\<lambda>x. c *\<^sub>R x) ` {x. g (c *\<^sub>R x) = 0} = {x. g x = 0}"
  proof
    show "{x. g x = 0} \<subseteq> (\<lambda>x. c *\<^sub>R x) ` {x. g (c *\<^sub>R x) = 0}"
    proof
      fix x assume "x \<in> {x. g x = 0}"
      thus "x \<in> (\<lambda>x. c *\<^sub>R x) ` {x. g (c *\<^sub>R x) = 0}" using c(1) by (intro image_eqI[of _ _ "inverse c *\<^sub>R x"]) simp_all
    qed
  qed auto
  ultimately have "negligible ((+) a ` {x. g x = 0})" by (simp only: negligible_translation)
  moreover have "(+) a ` {x. g x = 0} = {x. f x = 0}"
  proof
    show "{x. f x = 0} \<subseteq> (+) a ` {x. g x = 0}"
    proof
      fix x assume "x \<in> {x. f x = 0}"
      thus "x \<in> (+) a ` {x. g x = 0}" by (intro image_eqI[of _ _ "x - a"]) (simp_all add: g_def)
    qed
  qed (auto simp: g_def)
  ultimately show ?thesis by simp
qed

subsection \<open>Complex valued polynomials\<close>

definition complex_polynomial :: "('a::euclidean_space \<Rightarrow> complex) \<Rightarrow> bool" where
  "complex_polynomial f \<longleftrightarrow> real_polynomial_function (\<lambda>x. Re (f x)) \<and> real_polynomial_function (\<lambda>x. Im (f x))"

lemma complex_polynomial_intros:
  "complex_polynomial (\<lambda>x. c)"
  "complex_polynomial f \<Longrightarrow> complex_polynomial g \<Longrightarrow> complex_polynomial (\<lambda>x. f x + g x)"
  "complex_polynomial f \<Longrightarrow> complex_polynomial g \<Longrightarrow> complex_polynomial (\<lambda>x. f x - g x)"
  "complex_polynomial f \<Longrightarrow> complex_polynomial g \<Longrightarrow> complex_polynomial (\<lambda>x. f x * g x)"
  "complex_polynomial f \<Longrightarrow> complex_polynomial (\<lambda>x. cnj (f x))"
  unfolding complex_polynomial_def
  by (simp_all add: real_polynomial_function.intros(2,3,4) real_polynomial_function_diff real_polynomial_function_minus)

lemma complex_polynomial_sum: "(\<And>i. i \<in> I \<Longrightarrow> complex_polynomial (f i)) \<Longrightarrow> complex_polynomial (\<lambda>x. \<Sum>i\<in>I. f i x)"
  by (induction I rule: infinite_finite_induct) (simp_all add: complex_polynomial_intros)

lemma complex_polynomial_prod: "(\<And>i. i \<in> I \<Longrightarrow> complex_polynomial (f i)) \<Longrightarrow> complex_polynomial (\<lambda>x. \<Prod>i\<in>I. f i x)"
  by (induction I rule: infinite_finite_induct) (simp_all add: complex_polynomial_intros)

lemma complex_polynomial_entry: "complex_polynomial (\<lambda>M :: complex ^ 'n::finite ^ 'm::finite. M $ i $ j)"
proof -
  have "bounded_linear (\<lambda>M :: complex ^ 'n ^ 'm. Re (M $ i $ j))"
    by (intro bounded_linear_compose[OF bounded_linear_Re] bounded_linear_compose[OF bounded_linear_vec_nth] bounded_linear_vec_nth)
  moreover have "bounded_linear (\<lambda>M :: complex ^ 'n ^ 'm. Im (M $ i $ j))"
    by (intro bounded_linear_compose[OF bounded_linear_Im] bounded_linear_compose[OF bounded_linear_vec_nth] bounded_linear_vec_nth)
  ultimately show ?thesis unfolding complex_polynomial_def by (simp add: real_polynomial_function.intros(1))
qed

theorem negligible_complex_polynomial_zeros:
  assumes f: "complex_polynomial f" and a: "f a \<noteq> 0"
  shows "negligible {x. f x = 0}"
proof -
  have "Re (f a) \<noteq> 0 \<or> Im (f a) \<noteq> 0" using a by (simp add: complex_eq_iff)
  thus ?thesis
  proof
    assume "Re (f a) \<noteq> 0"
    hence "negligible {x. Re (f x) = 0}" using f unfolding complex_polynomial_def by (intro negligible_polynomial_zeros) auto
    thus ?thesis by (rule negligible_subset) auto
  next
    assume "Im (f a) \<noteq> 0"
    hence "negligible {x. Im (f x) = 0}" using f unfolding complex_polynomial_def by (intro negligible_polynomial_zeros) auto
    thus ?thesis by (rule negligible_subset) auto
  qed
qed

end
