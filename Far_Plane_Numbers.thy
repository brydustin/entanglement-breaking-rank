theory Far_Plane_Numbers
  imports "HOL-Analysis.Analysis"
begin

section \<open>Numbers for the planes that are orthogonal to the common vector\<close>

text \<open>Four complex numbers of modulus one with sum zero are two pairs of opposite numbers.\<close>

lemma four_units:
  fixes a b c d :: complex
  assumes "a * cnj a = 1" "b * cnj b = 1" "c * cnj c = 1" "d * cnj d = 1" and s: "a + b + c + d = 0"
  shows "a = - b \<and> c = - d \<or> a = - c \<and> b = - d \<or> a = - d \<and> b = - c"
proof (cases "a + b = 0")
  case True
  hence "a = - b" "c = - d" using s by (simp_all add: eq_neg_iff_add_eq_0 add.assoc)
  thus ?thesis by blast
next
  case False
  hence "cnj (a + b) \<noteq> 0" by (metis complex_cnj_zero_iff)
  moreover have "(a * b - c * d) * cnj (a + b) = 0"
  proof -
    have cd: "c + d = - (a + b)" using s by algebra
    have "a * b * cnj (a + b) = b * (a * cnj a) + a * (b * cnj b)" unfolding complex_cnj_add by algebra
    moreover have "c * d * cnj (c + d) = d * (c * cnj c) + c * (d * cnj d)" unfolding complex_cnj_add by algebra
    ultimately have "a * b * cnj (a + b) = a + b" "c * d * cnj (c + d) = c + d" using assms(1-4) by (simp_all add: add.commute)
    moreover have "c * d * cnj (a + b) = - (c * d * cnj (c + d))" unfolding cd by (simp add: algebra_simps)
    ultimately have "a * b * cnj (a + b) = a + b" "c * d * cnj (a + b) = a + b" using cd by simp_all
    thus ?thesis by (simp add: left_diff_distrib)
  qed
  ultimately have p: "a * b = c * d" by simp
  have "(a + c) * (a + d) = a * (a + b + c + d) + (c * d - a * b)" by algebra
  hence "(a + c) * (a + d) = 0" unfolding s p by simp
  hence "a = - c \<or> a = - d" by (auto simp: eq_neg_iff_add_eq_0)
  thus ?thesis
  proof
    assume h: "a = - c"
    have "b = - d" using s unfolding h by (simp add: eq_neg_iff_add_eq_0)
    thus ?thesis using h by blast
  next
    assume h: "a = - d"
    have "b = - c" using s unfolding h by (simp add: eq_neg_iff_add_eq_0)
    thus ?thesis using h by blast
  qed
qed

text \<open>The real scalar product of $\mathbb{C}=\mathbb{R}^2$ is $x\cdot y=\mathrm{Re}(\overline{x}y)$.\<close>

definition dot :: "complex \<Rightarrow> complex \<Rightarrow> real" where
  "dot x y = Re x * Re y + Im x * Im y"

lemma dot_add: "dot x (y + z) = dot x y + dot x z" and dot_scale: "dot x (of_real r * y) = r * dot x y"
  and dot_commute: "dot x y = dot y x" and dot_self: "dot x x = (cmod x)\<^sup>2" and dot_Re: "dot x y = Re (cnj x * y)"
  by (simp_all add: dot_def algebra_simps cmod_power2, simp add: power2_eq_square)

lemma quarter_turn:
  assumes "f = \<i> * e \<or> f = - \<i> * e"
  shows "Re f = - Im e \<and> Im f = Re e \<or> Re f = Im e \<and> Im f = - Re e"
  using assms by auto

lemma dot_product_sum:
  assumes "cmod e = 1" "f = \<i> * e \<or> f = - \<i> * e"
  shows "dot e x * dot e y + dot f x * dot f y = dot x y"
proof -
  have n: "(Re e)\<^sup>2 + (Im e)\<^sup>2 = 1" using assms(1) by (simp add: cmod_power2[symmetric])
  have "dot e x * dot e y + dot f x * dot f y = ((Re e)\<^sup>2 + (Im e)\<^sup>2) * dot x y"
    using quarter_turn[OF assms(2)]
  proof (elim disjE conjE)
    assume 1: "Re f = - Im e" and 2: "Im f = Re e"
    show ?thesis unfolding dot_def 1 2 by algebra
  next
    assume 1: "Re f = Im e" and 2: "Im f = - Re e"
    show ?thesis unfolding dot_def 1 2 by algebra
  qed
  thus ?thesis unfolding n by simp
qed

lemma dot_product_square:
  assumes "cmod e = 1"
  shows "Re (cnj (e\<^sup>2) * (x * y)) = 2 * (dot e x * dot e y) - dot x y"
proof -
  have n: "(Re e)\<^sup>2 + (Im e)\<^sup>2 = 1" using assms(1) by (simp add: cmod_power2[symmetric])
  have "Re (cnj (e\<^sup>2) * (x * y)) = 2 * (dot e x * dot e y) - ((Re e)\<^sup>2 + (Im e)\<^sup>2) * dot x y"
    unfolding dot_def by (simp add: power2_eq_square) algebra
  thus ?thesis unfolding n by simp
qed

text \<open>If $s_a\epsilon_a+s_b\epsilon_b=h$ with orthogonal unit vectors, then $s_a\epsilon_a=\frac12(h+\overline h\epsilon_a^2)$.\<close>

lemma component_formula:
  assumes "cmod e = 1" "f = \<i> * e \<or> f = - \<i> * e" and h: "h = of_real s * e + of_real r * f"
  shows "s = dot h e" and "of_real s * e = (h + cnj h * e\<^sup>2) / 2" and "(cmod h)\<^sup>2 = s\<^sup>2 + r\<^sup>2"
proof -
  have n: "(Re e)\<^sup>2 + (Im e)\<^sup>2 = 1" using assms(1) by (simp add: cmod_power2[symmetric])
  have "dot h e = s * ((Re e)\<^sup>2 + (Im e)\<^sup>2)" 
    using quarter_turn[OF assms(2)]
  proof (elim disjE conjE)
    assume 1: "Re f = - Im e" and 2: "Im f = Re e"
    show ?thesis unfolding h dot_def plus_complex.simps times_complex.simps complex.sel Re_complex_of_real Im_complex_of_real 1 2 by algebra
  next
    assume 1: "Re f = Im e" and 2: "Im f = - Re e"
    show ?thesis unfolding h dot_def plus_complex.simps times_complex.simps complex.sel Re_complex_of_real Im_complex_of_real 1 2 by algebra
  qed
  thus s: "s = dot h e" unfolding n by simp
  have "(h + cnj h * e\<^sup>2) / 2 = of_real (dot h e) * e + (h - h * (e * cnj e)) / 2"
  proof -
    have "2 * of_real (dot h e) = cnj h * e + h * cnj e" by (simp add: dot_def complex_eq_iff)
    hence "2 * (of_real (dot h e) * e) = (cnj h * e + h * cnj e) * e" by (simp only: mult.assoc[symmetric])
    thus ?thesis by (simp add: field_simps power2_eq_square)
  qed
  moreover have "e * cnj e = 1" using assms(1) by (simp only: complex_norm_square[symmetric]) simp
  ultimately show "of_real s * e = (h + cnj h * e\<^sup>2) / 2" unfolding s[symmetric] by simp
  have "(cmod h)\<^sup>2 = (s\<^sup>2 + r\<^sup>2) * ((Re e)\<^sup>2 + (Im e)\<^sup>2)"
    using quarter_turn[OF assms(2)]
  proof (elim disjE conjE)
    assume 1: "Re f = - Im e" and 2: "Im f = Re e"
    show ?thesis unfolding h cmod_power2 plus_complex.simps times_complex.simps complex.sel Re_complex_of_real Im_complex_of_real 1 2 by algebra
  next
    assume 1: "Re f = Im e" and 2: "Im f = - Re e"
    show ?thesis unfolding h cmod_power2 plus_complex.simps times_complex.simps complex.sel Re_complex_of_real Im_complex_of_real 1 2 by algebra
  qed
  thus "(cmod h)\<^sup>2 = s\<^sup>2 + r\<^sup>2" unfolding n by simp
qed

subsection \<open>The claim about $x$, $y$ and $h$\<close>

text \<open>Here $X=x/\sqrt3$ and $p$ is the number $p$ of the paper divided by $\sqrt3$.\<close>

lemma claim_numbers:
  fixes X Y h :: complex and p p' \<tau> :: real
  assumes h: "cmod h = 1" and t: "\<tau> \<noteq> 0"
    and X: "(cmod X)\<^sup>2 = 2 * p - 3 * p\<^sup>2" and Y: "(cmod Y)\<^sup>2 = 2 * p' - 3 * p'\<^sup>2" and p0: "0 \<le> p" "0 \<le> p'"
    and T: "(1 - 2 * p) * (1 - 2 * p') = \<tau>" and XY: "dot X Y + p * p' = 2 * \<tau>" and hs: "p' * dot h X + p * dot h Y = 0"
  shows "\<exists>\<mu> \<rho> \<rho>'. 0 < p \<and> 0 < p' \<and> X = of_real p * h * Complex \<mu> \<rho> \<and> Y = of_real p' * h * Complex (- \<mu>) \<rho>' \<and>
     \<rho> + \<rho>' \<noteq> 0 \<and> 1 - \<mu>\<^sup>2 - \<rho> * \<rho>' \<noteq> 0 \<and> p * p' * (1 - \<mu>\<^sup>2) \<noteq> \<tau>"
proof -
  have hh: "h * cnj h = 1" using h by (simp only: complex_norm_square[symmetric]) simp
  have p: "0 < p"
  proof (rule ccontr)
    assume "\<not> 0 < p"
    hence "p = 0" using p0 by simp
    hence "X = 0" "p = 0" using X by simp_all
    thus False using XY t by (simp add: dot_def)
  qed
  have p': "0 < p'"
  proof (rule ccontr)
    assume "\<not> 0 < p'"
    hence "p' = 0" using p0 by simp
    hence "Y = 0" "p' = 0" using Y by simp_all
    thus False using XY t by (simp add: dot_def)
  qed
  define \<mu> \<rho> \<rho>' where "\<mu> = dot h X / p" and "\<rho> = Im (cnj h * X) / p" and "\<rho>' = Im (cnj h * Y) / p'"
  have "dot h Y = - (p' * dot h X / p)" using hs p by (simp add: field_simps)
  hence dY: "dot h Y / p' = - \<mu>" unfolding \<mu>_def using p' by simp
  have cX: "cnj h * X = of_real p * Complex \<mu> \<rho>" using p by (simp add: complex_eq_iff \<mu>_def \<rho>_def dot_def)
  have cY: "cnj h * Y = of_real p' * Complex (- \<mu>) \<rho>'" unfolding dY[symmetric] using p' by (simp add: complex_eq_iff \<rho>'_def dot_def)
  have "X = h * (cnj h * X)" "Y = h * (cnj h * Y)" using hh by (simp_all add: mult.assoc[symmetric])
  hence XX: "X = of_real p * h * Complex \<mu> \<rho>" and YY: "Y = of_real p' * h * Complex (- \<mu>) \<rho>'" unfolding cX cY by (simp_all only: mult_ac)
  have nX: "(cmod X)\<^sup>2 = p\<^sup>2 * (\<mu>\<^sup>2 + \<rho>\<^sup>2)" and nY: "(cmod Y)\<^sup>2 = p'\<^sup>2 * (\<mu>\<^sup>2 + \<rho>'\<^sup>2)"
    unfolding XX YY norm_mult power_mult_distrib h by (simp_all add: cmod_power2)
  have "p * (p * (\<mu>\<^sup>2 + \<rho>\<^sup>2 + 3)) = p * 2" using X unfolding nX by (simp add: power2_eq_square algebra_simps)
  hence e: "p * (\<mu>\<^sup>2 + \<rho>\<^sup>2 + 3) = 2" using p by simp
  have "p' * (p' * (\<mu>\<^sup>2 + \<rho>'\<^sup>2 + 3)) = p' * 2" using Y unfolding nY by (simp add: power2_eq_square algebra_simps)
  hence e': "p' * (\<mu>\<^sup>2 + \<rho>'\<^sup>2 + 3) = 2" using p' by simp
  define g where "g = \<mu>\<^sup>2 - 1"
  have a: "2 * (1 - 2 * p) = p * (g + \<rho>\<^sup>2)" using e by (simp add: g_def algebra_simps)
  have a': "2 * (1 - 2 * p') = p' * (g + \<rho>'\<^sup>2)" using e' by (simp add: g_def algebra_simps)
  have "dot X Y = p * p' * (cmod h)\<^sup>2 * (\<rho> * \<rho>' - \<mu>\<^sup>2)"
    unfolding XX YY dot_def cmod_power2 by (simp add: power2_eq_square) algebra
  hence t2: "2 * \<tau> = p * p' * (\<rho> * \<rho>' - g)" using XY unfolding h by (simp add: g_def algebra_simps)
  have "4 * \<tau> = (2 * (1 - 2 * p)) * (2 * (1 - 2 * p'))" unfolding T[symmetric] by algebra
  also have "\<dots> = p * p' * ((g + \<rho>\<^sup>2) * (g + \<rho>'\<^sup>2))" unfolding a a' by algebra
  finally have "p * p' * ((g + \<rho>\<^sup>2) * (g + \<rho>'\<^sup>2)) = p * p' * (2 * (\<rho> * \<rho>' - g))" using t2 by (simp add: algebra_simps)
  hence G: "(g + \<rho>\<^sup>2) * (g + \<rho>'\<^sup>2) = 2 * (\<rho> * \<rho>' - g)" using p p' by simp
  have n0: "\<rho> * \<rho>' - g \<noteq> 0" using t2 t by auto
  have R: "\<rho> + \<rho>' \<noteq> 0"
  proof
    assume "\<rho> + \<rho>' = 0"
    hence r: "\<rho>' = - \<rho>" by simp
    have "(g + \<rho>\<^sup>2) * (g + \<rho>\<^sup>2 + 2) = 0" using G unfolding r by (simp add: power2_eq_square algebra_simps)
    moreover have "g + \<rho>\<^sup>2 \<noteq> 0" using n0 unfolding r by (simp add: power2_eq_square)
    ultimately have "\<mu>\<^sup>2 + \<rho>\<^sup>2 + 1 = 0" unfolding g_def by simp
    moreover have "0 \<le> \<mu>\<^sup>2 + \<rho>\<^sup>2" by simp
    ultimately show False by linarith
  qed
  have U: "1 - \<mu>\<^sup>2 - \<rho> * \<rho>' \<noteq> 0"
  proof
    assume "1 - \<mu>\<^sup>2 - \<rho> * \<rho>' = 0"
    hence r: "\<rho> * \<rho>' = - g" by (simp add: g_def)
    have g0: "g \<noteq> 0" using n0 unfolding r by simp
    have "(g + \<rho>\<^sup>2) * (g + \<rho>'\<^sup>2) = g * g + g * (\<rho>\<^sup>2 + \<rho>'\<^sup>2) + (\<rho> * \<rho>')\<^sup>2" by algebra
    hence "g * (2 * g + \<rho>\<^sup>2 + \<rho>'\<^sup>2 + 4) = 0" using G unfolding r by (simp add: power2_eq_square algebra_simps)
    hence "2 * \<mu>\<^sup>2 + \<rho>\<^sup>2 + \<rho>'\<^sup>2 + 2 = 0" using g0 by (simp add: g_def)
    moreover have "0 \<le> 2 * \<mu>\<^sup>2 + \<rho>\<^sup>2 + \<rho>'\<^sup>2" by simp
    ultimately show False by linarith
  qed
  have "p * p' * (1 - \<mu>\<^sup>2) \<noteq> \<tau>"
  proof
    assume "p * p' * (1 - \<mu>\<^sup>2) = \<tau>"
    moreover have "p * p' * (2 * (1 - \<mu>\<^sup>2)) = 2 * (p * p' * (1 - \<mu>\<^sup>2))" by algebra
    ultimately have "p * p' * (2 * (1 - \<mu>\<^sup>2)) = 2 * \<tau>" by simp
    hence "p * p' * (2 * (1 - \<mu>\<^sup>2)) = p * p' * (\<rho> * \<rho>' - g)" unfolding t2 .
    hence "2 * (1 - \<mu>\<^sup>2) = \<rho> * \<rho>' - g" using p p' by simp
    thus False using U by (simp add: g_def)
  qed
  thus ?thesis using p p' XX YY R U by blast
qed

end
