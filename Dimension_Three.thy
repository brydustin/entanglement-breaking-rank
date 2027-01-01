theory Dimension_Three
  imports Pauli_Orbits Rank_Lower_Bound
begin

section \<open>Dimension three\<close>

text \<open>The Weyl-Heisenberg orbit of the real vectors $(s,1,1)$ and $(-s,1+s,1+s)$.\<close>

definition root3 :: "3 \<Rightarrow> complex" where
  "root3 j = (if j = 1 then Complex (- 1 / 2) (sqrt 3 / 2) else if j = 2 then Complex (- 1 / 2) (- sqrt 3 / 2) else 1)"

lemma root3_sum: "(\<Sum>b\<in>UNIV. root3 (b * i) * cnj (root3 (b * j)) * cnj (root3 (b * k)) * root3 (b * l)) = (if i + l = j + k then 3 else 0)"
proof -
  have s: "sqrt 3 * sqrt 3 = 3" by simp
  have "\<forall>i j k l :: 3. (\<Sum>b\<in>UNIV. root3 (b * i) * cnj (root3 (b * j)) * cnj (root3 (b * k)) * root3 (b * l)) = (if i + l = j + k then 3 else 0)"
    unfolding forall_3 sum_3 by (simp add: root3_def complex_eq_iff algebra_simps)
  thus ?thesis by blast
qed

lemma shifted_sum:
  fixes s :: real
  defines "x \<equiv> \<lambda>i :: 3. if i = 0 then s else 1" and "y \<equiv> \<lambda>i :: 3. if i = 0 then - s else 1 + s"
  assumes "i + l = j + k"
  shows "(\<Sum>a\<in>UNIV. x (i - a) * y (j - a) * x (k - a) * y (l - a))
     = (if i = k \<and> j = l then s\<^sup>2 * (1 + s)\<^sup>2 + s\<^sup>2 + (1 + s)\<^sup>2 else 0) + (if i = j \<and> k = l then (1 - s) * (1 + s) * (1 + 2 * s) else 0)"
proof -
  have "\<forall>i j k l :: 3. i + l = j + k \<longrightarrow> (\<Sum>a\<in>UNIV. x (i - a) * y (j - a) * x (k - a) * y (l - a))
     = (if i = k \<and> j = l then s\<^sup>2 * (1 + s)\<^sup>2 + s\<^sup>2 + (1 + s)\<^sup>2 else 0) + (if i = j \<and> k = l then (1 - s) * (1 + s) * (1 + 2 * s) else 0)"
    unfolding forall_3 sum_3 x_def y_def by (simp add: algebra_simps power2_eq_square)
  thus ?thesis using assms(3) by blast
qed

lemma parameter_exists_three:
  fixes t :: real
  assumes t: "- 1 / 3 \<le> t" "t \<le> 1"
  shows "\<exists>s. t * ((s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2)) = (3 + t) * ((1 - s) * (1 + s) * (1 + 2 * s))"
proof -
  define g :: "real \<Rightarrow> real" where "g s = t * ((s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2)) - (3 + t) * ((1 - s) * (1 + s) * (1 + 2 * s))" for s
  have g0: "g 0 \<le> 0" using t by (simp add: g_def)
  have g1: "0 \<le> g (1 - sqrt 3)"
  proof -
    define r where "r = 1 - sqrt 3"
    have r: "r\<^sup>2 = 2 * r + 2" by (simp add: r_def power2_eq_square algebra_simps)
    have "8 * g r = (9 * t + 3) * ((r\<^sup>2 + 2) * (3 * r\<^sup>2 + 4 * r + 2))" unfolding g_def using r by algebra
    moreover have "3 * r\<^sup>2 + 4 * r + 2 = 3 * (r + 2 / 3)\<^sup>2 + 2 / 3" by (simp add: power2_eq_square algebra_simps)
    hence "3 * r\<^sup>2 + 4 * r + 2 \<ge> 0" by simp
    ultimately have "0 \<le> 8 * g r" using t by simp
    thus ?thesis by (simp add: r_def)
  qed
  have "continuous_on {1 - sqrt 3..0} g" unfolding g_def by (intro continuous_intros)
  from IVT2'[OF g0 g1 _ this] show ?thesis by (auto simp: g_def)
qed

theorem orbit_sum_three:
  fixes s t :: real
  assumes s: "t * ((s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2)) = (3 + t) * ((1 - s) * (1 + s) * (1 + 2 * s))" and t3: "3 + t > 0"
  shows "depolarizing_map t X = (\<Sum>(a, b)\<in>UNIV. (let R = outer (\<chi> i. root3 (b * i) * of_real (sqrt ((3 + t) / ((s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2))) * (if i - a = 0 then s else 1)))
      (\<chi> j. root3 (b * j) * of_real (if j - a = 0 then - s else 1 + s) * of_real (1 / sqrt 3)) in R ** X ** adj R))"
proof -
  define x y where "x i = (if i = 0 then s else 1)" and "y i = (if i = 0 then - s else 1 + s)" for i :: 3
  define N where "N = (s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2)"
  have "3 * s\<^sup>2 + 4 * s + 2 = 3 * (s + 2 / 3)\<^sup>2 + 2 / 3" by (simp add: power2_eq_square algebra_simps)
  moreover have "s\<^sup>2 + 2 > 0" "3 * (s + 2 / 3)\<^sup>2 + 2 / 3 > 0" by (simp_all add: add_nonneg_pos)
  ultimately have N: "N > 0" by (simp add: N_def)
  define r where "r = sqrt ((3 + t) / N)"
  have r: "r * r = (3 + t) / N" using N t3 by (simp add: r_def)
  have P: "r * r * ((1 - s) * (1 + s) * (1 + 2 * s)) = t" unfolding r using s N unfolding N_def[symmetric] by (simp add: field_simps)
  have Q: "r * r * (s\<^sup>2 * (1 + s)\<^sup>2 + s\<^sup>2 + (1 + s)\<^sup>2) = 1"
  proof -
    have "N = 3 * (s\<^sup>2 * (1 + s)\<^sup>2 + s\<^sup>2 + (1 + s)\<^sup>2) + (1 - s) * (1 + s) * (1 + 2 * s)" unfolding N_def by algebra
    hence "3 * (r * r * (s\<^sup>2 * (1 + s)\<^sup>2 + s\<^sup>2 + (1 + s)\<^sup>2)) = r * r * N - t" using P by algebra
    moreover have "r * r * N = 3 + t" unfolding r using N by simp
    ultimately show ?thesis by simp
  qed
  define u v where "u a b = (\<chi> i. root3 (b * i) * of_real (r * x (i - a)) :: complex ^ 3)"
    and "v a b = (\<chi> j. root3 (b * j) * of_real (y (j - a)) * of_real (1 / sqrt 3) :: complex ^ 3)" for a b :: 3
  define R where "R m = (case m of (a, b) \<Rightarrow> outer (u a b) (v a b))" for m
  have third_scale: "of_real (c * (1 / 3) * q) * (3 :: complex) = of_real (c * q)" for c q by simp
  have third: "1 / sqrt 3 * (1 / sqrt 3) = 1 / (3 :: real)" by simp
  have "(\<Sum>m\<in>UNIV. R m $ i $ j * cnj (R m $ k $ l)) = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = j \<and> k = l then 1 else 0)" for i j k l
  proof -
    have "(\<Sum>m\<in>UNIV. R m $ i $ j * cnj (R m $ k $ l))
        = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. of_real (r * r * (1 / 3) * (x (i - a) * y (j - a) * x (k - a) * y (l - a)))
            * (root3 (b * i) * cnj (root3 (b * j)) * cnj (root3 (b * k)) * root3 (b * l)))"
      unfolding sum_pair R_def third[symmetric] by (intro sum.cong refl) (simp only: prod.case outer_def u_def v_def vec_lambda_beta complex_cnj_mult complex_cnj_cnj complex_cnj_complex_of_real of_real_mult mult_ac)
    also have "\<dots> = of_real (r * r * (1 / 3) * (\<Sum>a\<in>UNIV. x (i - a) * y (j - a) * x (k - a) * y (l - a))) * (if i + l = j + k then 3 else 0)"
      unfolding sum_distrib_left[symmetric] root3_sum sum_distrib_right[symmetric] of_real_sum[symmetric] ..
    also have "\<dots> = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = j \<and> k = l then 1 else 0)"
    proof (cases "i + l = j + k")
      case False
      hence "(i = k \<and> j = l) = False" "(i = j \<and> k = l) = False" by (auto simp: add.commute)
      thus ?thesis using False by (simp only: if_False) simp
    next
      case True
      have "r * r * (\<Sum>a\<in>UNIV. x (i - a) * y (j - a) * x (k - a) * y (l - a)) = (if i = k \<and> j = l then 1 else 0) + (if i = j \<and> k = l then t else 0)"
      proof -
        have pull: "r * r * ((if A then q else 0) + (if B then q' else 0)) = (if A then r * r * q else 0) + (if B then r * r * q' else 0)" for A B q q'
          by (simp add: distrib_left)
        show ?thesis unfolding x_def y_def shifted_sum[OF True] pull P Q ..
      qed
      hence "of_real (r * r * (1 / 3) * (\<Sum>a\<in>UNIV. x (i - a) * y (j - a) * x (k - a) * y (l - a))) * (3 :: complex)
          = of_real ((if i = k \<and> j = l then 1 else 0) + (if i = j \<and> k = l then t else 0))"
        unfolding third_scale by (simp only:)
      thus ?thesis using True by (simp only: if_True) simp
    qed
    finally show ?thesis .
  qed
  from depolarizing_from_entries[OF this] have "depolarizing_map t X = (\<Sum>m\<in>UNIV. R m ** X ** adj (R m))" .
  thus ?thesis unfolding R_def u_def v_def x_def y_def r_def N_def Let_def by (simp add: case_prod_unfold)
qed

theorem entanglement_breaking_rank_three:
  assumes t: "- 1 / 3 \<le> t" "t \<le> 1"
  shows "entanglement_breaking_rank (depolarizing_map t :: complex ^ 3 ^ 3 \<Rightarrow> _) = 9"
proof -
  obtain s where s: "t * ((s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2)) = (3 + t) * ((1 - s) * (1 + s) * (1 + 2 * s))"
    using parameter_exists_three[OF t] by blast
  have t3: "3 + t > 0" using t by simp
  define R :: "3 \<times> 3 \<Rightarrow> complex ^ 3 ^ 3" where "R m = (case m of (a, b) \<Rightarrow> outer (\<chi> i. root3 (b * i) * of_real (sqrt ((3 + t) / ((s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2))) * (if i - a = 0 then s else 1)))
      (\<chi> j. root3 (b * j) * of_real (if j - a = 0 then - s else 1 + s) * of_real (1 / sqrt 3)))" for m
  have D: "depolarizing_map t X = (\<Sum>m\<in>UNIV. R m ** X ** adj (R m))" for X
    unfolding orbit_sum_three[OF s t3] R_def Let_def by (simp add: case_prod_unfold)
  obtain ms :: "(3 \<times> 3) list" where ms: "set ms = UNIV" "distinct ms" using finite_distinct_list[OF finite] by blast
  have "length (map R ms) = CARD(3) * CARD(3)" using distinct_card[OF ms(2)] ms(1) by simp
  moreover have "rank_one_kraus (depolarizing_map t) (map R ms)"
    unfolding rank_one_kraus_def
  proof (intro conjI ballI allI)
    fix M assume "M \<in> set (map R ms)"
    then obtain a b where "M = R (a, b)" by auto
    thus "\<exists>x y. M = outer x y" by (auto simp: R_def)
  next
    fix X
    show "depolarizing_map t X = (\<Sum>M\<leftarrow>map R ms. M ** X ** adj M)"
      using sum_list_distinct_conv_sum_set[OF ms(2), of "\<lambda>m. R m ** X ** adj (R m)"] ms(1) by (simp add: o_def D)
  qed
  ultimately show ?thesis using entanglement_breaking_rank_square[of t "map R ms"] t3 by simp
qed

end
