theory Star_Axes
  imports Axis_Basis
begin

section \<open>The axis system of a plane\<close>

lemma vector_normal_form:
  fixes u :: "complex ^ 'n"
  assumes n: "cinner u u = 1 / 3" and b: "(cmod (bilin u u))\<^sup>2 = (1 - s\<^sup>2) / 9" and s: "s\<^sup>2 < 1"
  shows "\<exists>\<omega> c (x :: real ^ 'n) y. cmod \<omega> = 1 \<and> (\<forall>j. u $ j = \<omega> * Complex (x $ j) (y $ j)) \<and> x \<bullet> y = 0 \<and>
     x \<bullet> x = (1 + c) / 6 \<and> y \<bullet> y = (1 - c) / 6 \<and> 0 < c \<and> c\<^sup>2 = 1 - s\<^sup>2"
proof -
  define \<beta> where "\<beta> = bilin u u"
  have b0: "\<beta> \<noteq> 0" using b s unfolding \<beta>_def by auto
  define \<omega> where "\<omega> = csqrt (\<beta> / of_real (cmod \<beta>))"
  have l2: "\<omega>\<^sup>2 = \<beta> / of_real (cmod \<beta>)" unfolding \<omega>_def by simp
  have "(cmod \<omega>)\<^sup>2 = 1" unfolding norm_power[symmetric] l2 using b0 by (simp add: norm_divide)
  hence l1: "cmod \<omega> = 1" by (simp add: power2_eq_1_iff) (metis abs_norm_cancel abs_1 abs_minus_cancel)
  have ll: "\<omega> * cnj \<omega> = 1" using l1 by (rule unit_product)
  define v where "v j = cnj \<omega> * u $ j" for j
  define x y :: "real ^ 'n" where "x = (\<chi> j. Re (v j))" and "y = (\<chi> j. Im (v j))"
  have u: "u $ j = \<omega> * Complex (x $ j) (y $ j)" for j
  proof -
    have "Complex (x $ j) (y $ j) = v j" by (simp add: x_def y_def complex_eq_iff)
    moreover have "\<omega> * v j = (\<omega> * cnj \<omega>) * u $ j" unfolding v_def by (simp only: mult.assoc)
    ultimately show ?thesis unfolding ll by simp
  qed
  have "cinner u u = (\<Sum>j\<in>UNIV. cnj (Complex (x $ j) (y $ j)) * Complex (x $ j) (y $ j))"
    unfolding cinner_def
  proof (rule sum.cong[OF refl])
    fix j
    have "cnj (u $ j) * u $ j = (\<omega> * cnj \<omega>) * (cnj (Complex (x $ j) (y $ j)) * Complex (x $ j) (y $ j))" unfolding u[of j] complex_cnj_mult by (simp only: mult_ac)
    thus "cnj (u $ j) * u $ j = cnj (Complex (x $ j) (y $ j)) * Complex (x $ j) (y $ j)" unfolding ll by simp
  qed
  also have "\<dots> = of_real (x \<bullet> x + y \<bullet> y)"
    unfolding inner_vec_def sum.distrib[symmetric] of_real_sum by (rule sum.cong[OF refl]) (simp add: complex_eq_iff)
  finally have "complex_of_real (x \<bullet> x + y \<bullet> y) = of_real (1 / 3)" unfolding n by simp
  hence 1: "x \<bullet> x + y \<bullet> y = 1 / 3" unfolding of_real_eq_iff .
  have "\<beta> = \<omega>\<^sup>2 * (\<Sum>j\<in>UNIV. Complex (x $ j) (y $ j) * Complex (x $ j) (y $ j))"
    unfolding \<beta>_def bilin_def sum_distrib_left by (rule sum.cong[OF refl]) (simp only: u power2_eq_square mult_ac)
  also have "(\<Sum>j\<in>UNIV. Complex (x $ j) (y $ j) * Complex (x $ j) (y $ j)) = Complex (x \<bullet> x - y \<bullet> y) (2 * (x \<bullet> y))"
    unfolding complex_eq_iff by (simp add: inner_vec_def sum_subtractf[symmetric] sum_distrib_left mult_ac)
  finally have e: "\<beta> = \<beta> / of_real (cmod \<beta>) * Complex (x \<bullet> x - y \<bullet> y) (2 * (x \<bullet> y))" unfolding l2 .
  have "\<beta> * of_real (cmod \<beta>) = \<beta> / of_real (cmod \<beta>) * Complex (x \<bullet> x - y \<bullet> y) (2 * (x \<bullet> y)) * of_real (cmod \<beta>)"
    by (rule arg_cong[OF e])
  also have "\<dots> = \<beta> * Complex (x \<bullet> x - y \<bullet> y) (2 * (x \<bullet> y))" using b0 by simp
  finally have "\<beta> * of_real (cmod \<beta>) = \<beta> * Complex (x \<bullet> x - y \<bullet> y) (2 * (x \<bullet> y))" .
  hence "of_real (cmod \<beta>) = Complex (x \<bullet> x - y \<bullet> y) (2 * (x \<bullet> y))" using b0 mult_left_cancel by blast
  hence 2: "x \<bullet> x - y \<bullet> y = cmod \<beta>" "x \<bullet> y = 0" by (simp_all add: complex_eq_iff)
  define c where "c = 3 * cmod \<beta>"
  have "x \<bullet> x = (1 + c) / 6" "y \<bullet> y = (1 - c) / 6" using 1 2(1) unfolding c_def by (simp_all add: field_simps)
  moreover have "0 < c" using b0 by (simp add: c_def)
  moreover have "c\<^sup>2 = 1 - s\<^sup>2" unfolding c_def power_mult_distrib using b by (simp add: \<beta>_def)
  ultimately show ?thesis using l1 u 2(2) by blast
qed

lemma vector_axes:
  fixes u :: "complex ^ 'n"
  assumes n: "cinner u u = 1 / 3" and b: "(cmod (bilin u u))\<^sup>2 = (1 - s\<^sup>2) / 9" and s: "s\<^sup>2 < 1" "s \<noteq> 0"
  shows "\<exists>p q (a :: real ^ 'n) b. cmod p = 1 \<and> cmod q = 1 \<and> a \<bullet> a = 1 \<and> b \<bullet> b = 1 \<and> a \<bullet> b = 0 \<and>
     (\<forall>j. of_real (sqrt 6) * u $ j = p * of_real (a $ j) + q * of_real (b $ j)) \<and> (Im (p * cnj q))\<^sup>2 = s\<^sup>2"
proof -
  obtain \<omega> c and x y :: "real ^ 'n" where l: "cmod \<omega> = 1" and u: "\<And>j. u $ j = \<omega> * Complex (x $ j) (y $ j)" and xy: "x \<bullet> y = 0"
    and xx: "x \<bullet> x = (1 + c) / 6" and yy: "y \<bullet> y = (1 - c) / 6" and c: "0 < c" "c\<^sup>2 = 1 - s\<^sup>2"
    using vector_normal_form[OF n b s(1)] by blast
  have "c\<^sup>2 < 1" using c(2) s(2) by simp
  hence c1: "c < 1" using c(1) by (simp add: abs_square_less_1)
  define r r' where "r = sqrt ((1 + c) / 2)" and "r' = sqrt ((1 - c) / 2)"
  have r: "r\<^sup>2 = (1 + c) / 2" "r'\<^sup>2 = (1 - c) / 2" "r > 0" "r' > 0" unfolding r_def r'_def using c c1 by simp_all
  define a0 b0 where "a0 = (sqrt 3 / r) *\<^sub>R x" and "b0 = (sqrt 3 / r') *\<^sub>R y"
  have a0: "a0 \<bullet> a0 = 1"
  proof -
    have "a0 \<bullet> a0 = (sqrt 3)\<^sup>2 / r\<^sup>2 * (x \<bullet> x)" by (simp add: a0_def power2_eq_square)
    thus ?thesis unfolding r xx using c(1) by (simp add: field_simps)
  qed
  have b0: "b0 \<bullet> b0 = 1"
  proof -
    have "b0 \<bullet> b0 = (sqrt 3)\<^sup>2 / r'\<^sup>2 * (y \<bullet> y)" by (simp add: b0_def power2_eq_square)
    thus ?thesis unfolding r yy using c1 by (simp add: field_simps)
  qed
  have ab0: "a0 \<bullet> b0 = 0" by (simp add: a0_def b0_def xy)
  define h where "h = 1 / sqrt 2"
  have h: "h * h = 1 / 2" "sqrt 2 * h = 1" by (simp_all add: h_def)
  define a b where "a = h *\<^sub>R (a0 + b0)" and "b = h *\<^sub>R (a0 - b0)"
  define p q where "p = \<omega> * Complex r r'" and "q = \<omega> * Complex r (- r')"
  have s2: "a0 $ j = sqrt 2 * ((a $ j + b $ j) / 2)" "b0 $ j = sqrt 2 * ((a $ j - b $ j) / 2)" for j
  proof -
    have "sqrt 2 * ((a $ j + b $ j) / 2) = (sqrt 2 * h) * a0 $ j" "sqrt 2 * ((a $ j - b $ j) / 2) = (sqrt 2 * h) * b0 $ j"
      unfolding a_def b_def by (simp_all add: algebra_simps)
    thus "a0 $ j = sqrt 2 * ((a $ j + b $ j) / 2)" "b0 $ j = sqrt 2 * ((a $ j - b $ j) / 2)" unfolding h by simp_all
  qed
  have rn: "(cmod (Complex r r'))\<^sup>2 = 1" "(cmod (Complex r (- r')))\<^sup>2 = 1" unfolding cmod_power2 using r(1,2) by (simp_all add: field_simps)
  hence "cmod (Complex r r') = 1" "cmod (Complex r (- r')) = 1" by (simp_all add: power2_eq_1_iff) (metis abs_norm_cancel abs_1 abs_minus_cancel)+
  hence "cmod p = 1" "cmod q = 1" unfolding p_def q_def norm_mult l by simp_all
  moreover have "a \<bullet> a = h * h * (a0 \<bullet> a0 + b0 \<bullet> b0 + 2 * (a0 \<bullet> b0))" "b \<bullet> b = h * h * (a0 \<bullet> a0 + b0 \<bullet> b0 - 2 * (a0 \<bullet> b0))" "a \<bullet> b = h * h * (a0 \<bullet> a0 - b0 \<bullet> b0)"
    unfolding a_def b_def by (simp_all add: inner_simps inner_commute[of b0 a0] algebra_simps)
  hence "a \<bullet> a = 1" "b \<bullet> b = 1" "a \<bullet> b = 0" unfolding h a0 b0 ab0 by simp_all
  moreover have "of_real (sqrt 6) * u $ j = p * of_real (a $ j) + q * of_real (b $ j)" for j
  proof -
    have x: "sqrt 3 * x $ j = r * a0 $ j" "sqrt 3 * y $ j = r' * b0 $ j" unfolding a0_def b0_def using r(3,4) by simp_all
    have s6: "sqrt 6 = sqrt 2 * sqrt 3" by (simp add: real_sqrt_mult[symmetric])
    have t: "sqrt 6 * z = \<rho> * w" if "sqrt 3 * z = \<rho> * (sqrt 2 * (w / 2))" for z w \<rho>
    proof -
      have "sqrt 6 * z = sqrt 2 * (sqrt 3 * z)" unfolding s6 by (simp only: mult.assoc)
      also have "\<dots> = (sqrt 2 * sqrt 2) * (\<rho> * (w / 2))" unfolding that by (simp only: mult_ac)
      finally show ?thesis by simp
    qed
    have "sqrt 6 * x $ j = r * (a $ j + b $ j)" "sqrt 6 * y $ j = r' * (a $ j - b $ j)"
      by (rule t, rule x[unfolded s2])+
    hence "of_real (sqrt 6) * Complex (x $ j) (y $ j) = Complex r r' * of_real (a $ j) + Complex r (- r') * of_real (b $ j)"
      by (simp add: complex_eq_iff algebra_simps)
    hence "\<omega> * (of_real (sqrt 6) * Complex (x $ j) (y $ j)) = p * of_real (a $ j) + q * of_real (b $ j)"
      unfolding p_def q_def by (simp only: distrib_left mult.assoc)
    thus ?thesis unfolding u by (simp only: mult.left_commute)
  qed
  moreover have "(Im (p * cnj q))\<^sup>2 = s\<^sup>2"
  proof -
    have "p * cnj q = (\<omega> * cnj \<omega>) * (Complex r r' * cnj (Complex r (- r')))" unfolding p_def q_def complex_cnj_mult by (simp only: mult_ac)
    hence "Im (p * cnj q) = 2 * (r * r')" unfolding unit_product[OF l] by simp
    hence "(Im (p * cnj q))\<^sup>2 = 4 * (r\<^sup>2 * r'\<^sup>2)" by (simp add: power_mult_distrib)
    also have "\<dots> = 1 - c\<^sup>2" unfolding r by (simp add: field_simps power2_eq_square)
    finally show ?thesis unfolding c(2) by simp
  qed
  ultimately show ?thesis by blast
qed

end
