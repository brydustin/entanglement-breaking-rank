theory Isometries_Of_Minors
  imports Exterior_Square
begin

section \<open>Isometries with given minors\<close>

lemma orthonormalize:
  fixes u v :: "complex ^ 4"
  assumes D: "cinner u u * cinner v v - cinner u v * cinner v u = 1"
  shows "\<exists>V :: complex ^ 2 ^ 4. adj V ** V = mat 1 \<and> (\<forall>p q. minor2 V p q = u $ p * v $ q - v $ p * u $ q)"
proof -
  define n where "n = norm u"
  have uu: "cinner u u = of_real (n * n)" unfolding n_def cinner_def norm_vec_def L2_set_def
    by (simp add: complex_norm_square[symmetric] power2_eq_square[symmetric] sum_nonneg mult.commute)
  have n0: "n \<noteq> 0"
  proof
    assume "n = 0"
    hence "u = 0" unfolding n_def by simp
    thus False using D by (simp add: cinner_def)
  qed
  define r where "r = complex_of_real n"
  have r: "r \<noteq> 0" "cnj r = r" "cinner u u = r * r" using n0 uu by (simp_all add: r_def)
  define g where "g = cinner u v / r"
  have cg: "cinner v u = cnj (cinner u v)" by (simp add: cinner_def mult.commute)
  define V :: "complex ^ 2 ^ 4" where "V = (\<chi> i j. if j = 1 then u $ i / r else r * v $ i - g * u $ i)"
  have V: "V $ i $ 1 = u $ i / r" "V $ i $ 2 = r * v $ i - g * u $ i" for i by (simp_all add: V_def)
  have gr: "g * r = cinner u v" using r(1) by (simp add: g_def)
  have cgr: "cnj g * r = cinner v u" using arg_cong[OF gr, of cnj] unfolding cg by (simp add: r(2))
  have L: "(\<Sum>p\<in>UNIV. cnj (u $ p) * u $ p) = r * r" "(\<Sum>p\<in>UNIV. cnj (u $ p) * v $ p) = g * r" "(\<Sum>p\<in>UNIV. cnj (v $ p) * u $ p) = cnj g * r"
    "(\<Sum>p\<in>UNIV. cnj (v $ p) * v $ p) = cinner v v" unfolding gr cgr r(3)[symmetric] by (simp_all add: cinner_def)
  have D': "r * r * cinner v v - g * r * (cnj g * r) = 1" using D unfolding r(3) gr cgr .
  have E11: "(adj V ** V) $ 1 $ 1 = 1"
  proof -
    have "(adj V ** V) $ 1 $ 1 = (\<Sum>p\<in>UNIV. cnj (u $ p) * u $ p) / (r * r)"
      unfolding adj_def matrix_matrix_mult_def vec_lambda_beta V complex_cnj_divide r(2) sum_divide_distrib by simp
    thus ?thesis unfolding L using r(1) by simp
  qed
  have E12: "(adj V ** V) $ 1 $ 2 = 0"
  proof -
    have "(adj V ** V) $ 1 $ 2 = (\<Sum>p\<in>UNIV. cnj (u $ p) * v $ p) - g / r * (\<Sum>p\<in>UNIV. cnj (u $ p) * u $ p)"
      unfolding adj_def matrix_matrix_mult_def vec_lambda_beta V complex_cnj_divide r(2) sum_distrib_left sum_subtractf[symmetric] using r(1) by (simp add: field_simps)
    thus ?thesis unfolding L using r(1) by simp
  qed
  have E21: "(adj V ** V) $ 2 $ 1 = 0"
  proof -
    have "(adj V ** V) $ 2 $ 1 = cnj ((adj V ** V) $ 1 $ 2)" unfolding adj_def matrix_matrix_mult_def by (simp add: mult.commute)
    thus ?thesis unfolding E12 by simp
  qed
  have E22: "(adj V ** V) $ 2 $ 2 = 1"
  proof -
    have "(adj V ** V) $ 2 $ 2 = r * r * (\<Sum>p\<in>UNIV. cnj (v $ p) * v $ p) - r * g * (\<Sum>p\<in>UNIV. cnj (v $ p) * u $ p)
        - cnj g * r * (\<Sum>p\<in>UNIV. cnj (u $ p) * v $ p) + cnj g * g * (\<Sum>p\<in>UNIV. cnj (u $ p) * u $ p)"
      unfolding adj_def matrix_matrix_mult_def vec_lambda_beta V complex_cnj_diff complex_cnj_mult r(2) sum_distrib_left sum_subtractf[symmetric] sum.distrib[symmetric]
      by (rule sum.cong[OF refl]) algebra
    also have "\<dots> = r * r * cinner v v - g * r * (cnj g * r)" unfolding L by algebra
    finally show ?thesis unfolding D' .
  qed
  have "adj V ** V = mat 1" unfolding vec_eq_iff forall_2 E11 E12 E21 E22 by (simp add: mat_def)
  moreover have "minor2 V p q = u $ p * v $ q - v $ p * u $ q" for p q unfolding minor2_def V using r(1) by (simp add: field_simps)
  ultimately show ?thesis by blast
qed

lemma isometry_of_minors:
  fixes u v :: "complex ^ 4"
  assumes W: "wedge (\<chi> i j. if j = 1 then u $ i else v $ i) = w" and n: "cinner w w = 1"
  shows "\<exists>V :: complex ^ 2 ^ 4. adj V ** V = mat 1 \<and> wedge V = w"
proof -
  define U :: "complex ^ 2 ^ 4" where "U = (\<chi> i j. if j = 1 then u $ i else v $ i)"
  have U: "U $ i $ 1 = u $ i" "U $ i $ 2 = v $ i" for i by (simp_all add: U_def)
  have "det2 (adj U ** U) = 1" using cinner_wedge[of U U] unfolding W[folded U_def] n ..
  hence "cinner u u * cinner v v - cinner u v * cinner v u = 1" unfolding det2_def adj_def matrix_matrix_mult_def vec_lambda_beta U cinner_def .
  from orthonormalize[OF this] obtain V :: "complex ^ 2 ^ 4" where V: "adj V ** V = mat 1" and m: "\<And>p q. minor2 V p q = u $ p * v $ q - v $ p * u $ q" by blast
  have "minor2 V p q = minor2 U p q" for p q unfolding m unfolding minor2_def U by (simp add: mult.commute)
  hence "minor2 V = minor2 U" by (intro ext)
  hence "wedge V = wedge U" unfolding wedge_def by (simp only:)
  thus ?thesis using V W[folded U_def] by auto
qed

text \<open>Every isotropic unit vector with a first coordinate different from zero belongs to an isometry.\<close>

theorem isometry_of_isotropic_vector:
  fixes w :: "complex ^ 6"
  assumes i: "bilin w w = 0" and n: "cinner w w = 1" and w1: "w $ 1 \<noteq> 0"
  shows "\<exists>V :: complex ^ 2 ^ 4. adj V ** V = mat 1 \<and> wedge V = w"
proof -
  define a a' b b' c c' where "a = q2 * (w $ 1 + \<i> * w $ 2)" and "a' = q2 * (w $ 1 - \<i> * w $ 2)"
    and "b = q2 * (w $ 3 + \<i> * w $ 4)" and "b' = q2 * (\<i> * w $ 4 - w $ 3)" and "c = q2 * (w $ 5 + \<i> * w $ 6)" and "c' = q2 * (w $ 5 - \<i> * w $ 6)"
  have i': "w $ 1 * w $ 1 + w $ 2 * w $ 2 + w $ 3 * w $ 3 + w $ 4 * w $ 4 + w $ 5 * w $ 5 + w $ 6 * w $ 6 = 0" using i by (simp add: bilin_def sum_6)
  have ii: "\<i> * \<i> = - 1" by simp
  have P: "a * a' - b * b' + c * c' = 0" unfolding a_def a'_def b_def b'_def c_def c'_def using i' ii q2(1) by algebra
  have rec: "q2 * (a + a') = w $ 1" "- \<i> * q2 * (a - a') = w $ 2" "q2 * (b - b') = w $ 3" "- \<i> * q2 * (b + b') = w $ 4" "q2 * (c + c') = w $ 5" "- \<i> * q2 * (c - c') = w $ 6"
    unfolding a_def a'_def b_def b'_def c_def c'_def using ii q2(1) by algebra+
  have "\<exists>(u :: complex ^ 4) (v :: complex ^ 4). u $ 1 * v $ 2 - v $ 1 * u $ 2 = a \<and> u $ 3 * v $ 4 - v $ 3 * u $ 4 = a' \<and> u $ 1 * v $ 3 - v $ 1 * u $ 3 = b
      \<and> u $ 2 * v $ 4 - v $ 2 * u $ 4 = b' \<and> u $ 1 * v $ 4 - v $ 1 * u $ 4 = c \<and> u $ 2 * v $ 3 - v $ 2 * u $ 3 = c'"
  proof (cases "a = 0")
    case False
    have "a' = (b * b' - c * c') / a" using P False by (simp add: field_simps)
    thus ?thesis using False
      by (intro exI[of _ "\<chi> i :: 4. if i = 1 then 1 else if i = 2 then 0 else if i = 3 then - c' / a else - b' / a"] exI[of _ "\<chi> i :: 4. if i = 1 then 0 else if i = 2 then a else if i = 3 then b else c"]) (simp add: field_simps)
  next
    case True
    hence a': "a' \<noteq> 0" using rec(1) w1 by auto
    have "b * b' = c * c'" using P True by simp
    thus ?thesis using True a'
      by (intro exI[of _ "\<chi> i :: 4. if i = 1 then c / a' else if i = 2 then b' / a' else if i = 3 then 1 else 0"] exI[of _ "\<chi> i :: 4. if i = 1 then - b else if i = 2 then - c' else if i = 3 then 0 else a'"]) (simp add: field_simps)
  qed
  then obtain u v :: "complex ^ 4" where uv: "u $ 1 * v $ 2 - v $ 1 * u $ 2 = a" "u $ 3 * v $ 4 - v $ 3 * u $ 4 = a'" "u $ 1 * v $ 3 - v $ 1 * u $ 3 = b"
      "u $ 2 * v $ 4 - v $ 2 * u $ 4 = b'" "u $ 1 * v $ 4 - v $ 1 * u $ 4 = c" "u $ 2 * v $ 3 - v $ 2 * u $ 3 = c'" by blast
  have "wedge (\<chi> i j. if j = 1 then u $ i else v $ i) $ k = w $ k" for k
  proof -
    have m: "minor2 (\<chi> i j. if j = 1 then u $ i else v $ i) p q = u $ p * v $ q - v $ p * u $ q" for p q by (simp add: minor2_def)
    show ?thesis using exhaust_6[of k] by (elim disjE; simp only: wedge_entries m uv rec)
  qed
  hence "wedge (\<chi> i j. if j = 1 then u $ i else v $ i) = w" by (simp only: vec_eq_iff simp_thms)
  from isometry_of_minors[OF this n] show ?thesis .
qed

end
